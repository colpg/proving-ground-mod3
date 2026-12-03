import Mod3.Statements
open Mod3
namespace TapSplice

/-- A wire read after a prefix, with input i fixed to c and the remaining inputs drawn from x. -/
def wireOnFace (n i : Nat) (c : Bool) (pre : List Gate) (w : Nat) (x : Nat → Bool) : Bool :=
  let input := (List.range (n+1)).map (fun j => if j<i then x j else if j=i then c else x (j-1))
  (run pre input).getD w false

/-- Each gate kept when the two readers of i are erased has two nonconstant arguments on the near face. -/
def regular (n i : Nat) (c : Bool) (C : List Gate) : Prop :=
  ∀ (pre : List Gate) (g : Gate) (post : List Gate), C = pre++g::post →
    g.a ≠ i → g.b ≠ i → ∀ w, w=g.a ∨ w=g.b →
    ¬ ∃ b : Bool, ∀ x, wireOnFace n i c pre w x = b

end TapSplice
abbrev Tap.tight_two_readers.Statement : Prop :=
  ∀ (n L v : Nat) (c : Bool) (C : List Gate) (out : Nat), 2 ≤ n → 1 ≤ L →
    v % 2^n ≠ v/2 % 2^n → v/2 % 2^n ≠ v/4 % 2^n → v % 2^n ≠ v/4 % 2^n →
    C.length ≤ L+2 → Computes (n+1) C out (sym v) →
    ¬ HasSize n (sym (if c then v/2 else v%2^(n+1))) (L-1) →
    C.length=L+2 ∧ out=n+1+(L+2)-1 ∧ ∃ i ≤ n,
      C.countP (fun g => g.a==i || g.b==i)=2 ∧
      (∃ first rest, C=first::rest ∧ (first.a=i ∨ first.b=i)) ∧ TapSplice.regular n i c C
abbrev Tap.splice_two_readers.Statement : Prop :=
  ∀ (n L v i : Nat) (c : Bool) (C : List Gate) (out : Nat), 2 ≤ n → 1 ≤ L → i ≤ n →
    C.length=L+2 → out=n+1+(L+2)-1 → Computes (n+1) C out (sym v) →
    ¬ HasSize n (sym (if c then v/2 else v%2^(n+1))) (L-1) →
    C.countP (fun g => g.a==i || g.b==i)=2 →
    (∃ first rest, C=first::rest ∧ (first.a=i ∨ first.b=i)) → TapSplice.regular n i c C →
    (∃ k, k<n ∧ (if c then v/2 else v%2^(n+1)).testBit k ≠ (if c then v/2 else v%2^(n+1)).testBit (k+1)) →
    ∃ D : List Gate, D.length=L ∧ Computes n D (n+L-1) (sym (if c then v/2 else v%2^(n+1))) ∧
      HasTaps n D (sym (if c then v%2^(n+1) else v/2))
abbrev Tap.tap_reduction.Statement : Prop :=
  ∀ (n L v : Nat) (c : Bool) (C : List Gate) (out : Nat), 2 ≤ n → 1 ≤ L →
    v % 2 ^ n ≠ v / 2 % 2 ^ n → v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n → v % 2 ^ n ≠ v / 4 % 2 ^ n →
    C.length ≤ L + 2 → Computes (n + 1) C out (sym v) →
    ¬ HasSize n (sym (if c then v / 2 else v % 2 ^ (n + 1))) (L - 1) →
    ∃ D : List Gate, D.length = L ∧ Computes n D (n + L - 1) (sym (if c then v / 2 else v % 2 ^ (n + 1))) ∧ HasTaps n D (sym (if c then v % 2 ^ (n + 1) else v / 2))
open Mod3
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-!
Adapted for Sym.step by Excelsior from the Apache-2.0 proof of Mod3.step
in colpg/proving-ground-mod3 at 6662667b0825010c6e66c62661aafdf00eca43b6.
The chain machinery below is from that proof; symmetric-profile separation is new.

A proof of `Sym.step`. It works in a second model, "chains by value": a gate stores the functions
it reads, not wire numbers, and may read anything available or its negation. Deleting a gate then
needs no renumbering. The two bridges to the goal's own model are at the end.
-/

namespace KardashevTightProof

abbrev Asg := Nat → Bool
abbrev Fn := Asg → Bool

/-- The truth table read as a function. -/
def tab (op : Nat) (p q : Bool) : Bool := op.testBit (2 * p.toNat + q.toNat)

/-- A truth table made from a function. -/
def mkOp (f : Bool → Bool → Bool) : Nat :=
  (f false false).toNat + 2 * (f false true).toNat + 4 * (f true false).toNat + 8 * (f true true).toNat

theorem tab_mkOp (f : Bool → Bool → Bool) (p q : Bool) : tab (mkOp f) p q = f p q := by
  unfold tab mkOp
  cases p <;> cases q <;>
    (generalize f false false = a; generalize f false true = b
     generalize f true false = c; generalize f true true = d
     cases a <;> cases b <;> cases c <;> cases d <;> decide)

def cF : Fn := fun _ => false
def proj (i : Nat) : Fn := fun x => x i
def neg (f : Fn) : Fn := fun x => !f x

theorem neg_neg (f : Fn) : neg (neg f) = f := by
  funext x; simp [neg]

/-- A gate that stores the functions it reads. -/
structure SGate where
  op : Nat
  a : Fn
  b : Fn

def SGate.val (g : SGate) : Fn := fun x => tab g.op (g.a x) (g.b x)

/-- Available, or the negation of something available. -/
def Lit (A : Fn → Prop) (f : Fn) : Prop := A f ∨ A (neg f)

theorem Lit.neg {A : Fn → Prop} {f : Fn} (h : Lit A f) : Lit A (neg f) := by
  rcases h with h | h
  · exact Or.inr (by rwa [neg_neg])
  · exact Or.inl h

theorem Lit_mono {A A' : Fn → Prop} (h : ∀ f, A f → Lit A' f) {f : Fn} (hf : Lit A f) : Lit A' f := by
  rcases hf with hf | hf
  · exact h f hf
  · have := (h _ hf).neg
    rwa [neg_neg] at this

/-- Every gate reads literals of what is available: `A`, then also the values of earlier gates. -/
def V (A : Fn → Prop) : List SGate → Prop
  | [] => True
  | g :: gs => Lit A g.a ∧ Lit A g.b ∧ V (fun f => A f ∨ f = g.val) gs

/-- What is available after the chain. -/
def End (A : Fn → Prop) (gs : List SGate) (f : Fn) : Prop := A f ∨ ∃ g, g ∈ gs ∧ f = g.val

theorem V_mono : ∀ (gs : List SGate) {A A' : Fn → Prop}, (∀ f, A f → Lit A' f) → V A gs → V A' gs
  | [], _, _, _, _ => trivial
  | g :: gs, A, A', h, hv => by
    obtain ⟨ha, hb, hr⟩ := hv
    refine ⟨Lit_mono h ha, Lit_mono h hb, V_mono gs ?_ hr⟩
    intro f hf
    rcases hf with hf | hf
    · rcases h f hf with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h1)
    · exact Or.inl (Or.inr hf)

theorem End_cons {A : Fn → Prop} {g : SGate} {gs : List SGate} {f : Fn} :
    End A (g :: gs) f ↔ End (fun f => A f ∨ f = g.val) gs f := by
  unfold End
  constructor
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨k, hk, rfl⟩
  · rintro ((h | h) | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- The arguments of a gate inside a valid chain are literals of what came before it. -/
theorem V_args : ∀ (pre : List SGate) {A : Fn → Prop} {d : SGate} {post : List SGate},
    V A (pre ++ d :: post) → Lit (End A pre) d.a ∧ Lit (End A pre) d.b
  | [], _, _, _, hv => ⟨Lit_mono (fun _ h => Or.inl (Or.inl h)) hv.1, Lit_mono (fun _ h => Or.inl (Or.inl h)) hv.2.1⟩
  | g :: pre, A, d, post, hv => by
    have ih := V_args pre hv.2.2
    exact ⟨Lit_mono (fun _ h => Or.inl (End_cons.mpr h)) ih.1, Lit_mono (fun _ h => Or.inl (End_cons.mpr h)) ih.2⟩

/-- A gate whose value was already available as a literal can be taken out. -/
theorem V_delete : ∀ (pre : List SGate) {A : Fn → Prop} {d : SGate} {post : List SGate},
    V A (pre ++ d :: post) → Lit (End A pre) d.val → V A (pre ++ post)
  | [], A, d, post, hv, hd => by
    have hd' : Lit A d.val := Lit_mono (fun f h => by
      rcases h with h | ⟨k, hk, _⟩
      · exact Or.inl h
      · cases hk) hd
    refine V_mono post ?_ hv.2.2
    intro f hf
    rcases hf with hf | rfl
    · exact Or.inl hf
    · exact hd'
  | g :: pre, A, d, post, hv, hd => by
    refine ⟨hv.1, hv.2.1, V_delete pre hv.2.2 ?_⟩
    exact Lit_mono (fun _ h => Or.inl (End_cons.mp h)) hd

/-- After the deletion, whatever was available at the end still is, as a literal. -/
theorem End_delete {A : Fn → Prop} {pre post : List SGate} {d : SGate} {f : Fn}
    (hd : Lit (End A pre) d.val) (hf : End A (pre ++ d :: post) f) : Lit (End A (pre ++ post)) f := by
  have up : ∀ f, End A pre f → Lit (End A (pre ++ post)) f := by
    intro f h
    rcases h with h | ⟨k, hk, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩)
  rcases hf with h | ⟨k, hk, rfl⟩
  · exact Or.inl (Or.inl h)
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inl (Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Lit_mono up hd
      · exact Or.inl (Or.inr ⟨k, List.mem_append_right _ hk, rfl⟩)

/-- A function of one bit, applied after `b`, is `b`, its negation, or a constant. -/
theorem unary_cases (u : Bool → Bool) (b : Fn) :
    (fun x => u (b x)) = b ∨ (fun x => u (b x)) = neg b ∨ (fun x => u (b x)) = cF ∨ (fun x => u (b x)) = neg cF := by
  cases h0 : u false <;> cases h1 : u true
  · right; right; left
    funext x; simp only [cF]; cases hb : b x <;> simp [h0, h1]
  · left
    funext x; cases hb : b x <;> simp [h0, h1]
  · right; left
    funext x; simp only [neg]; cases hb : b x <;> simp [h0, h1]
  · right; right; right
    funext x; simp only [neg, cF]; cases hb : b x <;> simp [h0, h1]

theorem Lit_unary {E : Fn → Prop} (hE : E cF) (u : Bool → Bool) {b : Fn} (hb : Lit E b) :
    Lit E (fun x => u (b x)) := by
  rcases unary_cases u b with h | h | h | h <;> rw [h]
  · exact hb
  · exact hb.neg
  · exact Or.inl hE
  · exact Or.inr (by rw [neg_neg]; exact hE)

def IsConst (a : Fn) : Prop := a = cF ∨ a = neg cF

/-- A gate with a constant argument has a value that is a literal of its other argument or a constant. -/
theorem Lit_val_of_const {E : Fn → Prop} (hE : E cF) {d : SGate} (ha : Lit E d.a) (hb : Lit E d.b)
    (hc : IsConst d.a ∨ IsConst d.b) : Lit E d.val := by
  rcases hc with (h | h) | (h | h)
  · have : d.val = fun x => (tab d.op false) (d.b x) := by funext x; simp [SGate.val, h, cF]
    rw [this]; exact Lit_unary hE _ hb
  · have : d.val = fun x => (tab d.op true) (d.b x) := by funext x; simp [SGate.val, h, cF, neg]
    rw [this]; exact Lit_unary hE _ hb
  · have : d.val = fun x => (fun p => tab d.op p false) (d.a x) := by funext x; simp [SGate.val, h, cF]
    rw [this]; exact Lit_unary hE (fun p => tab d.op p false) ha
  · have : d.val = fun x => (fun p => tab d.op p true) (d.a x) := by funext x; simp [SGate.val, h, cF, neg]
    rw [this]; exact Lit_unary hE (fun p => tab d.op p true) ha

/-! ## Fixing one input -/

/-- The assignment `x` with the value `c` put in at place `i`. -/
def ins (i : Nat) (c : Bool) (x : Asg) : Asg := fun j => if j < i then x j else if j = i then c else x (j - 1)

def rho (i : Nat) (c : Bool) (f : Fn) : Fn := fun x => f (ins i c x)

def rhoG (i : Nat) (c : Bool) (g : SGate) : SGate := ⟨g.op, rho i c g.a, rho i c g.b⟩

theorem rho_neg (i : Nat) (c : Bool) (f : Fn) : rho i c (neg f) = neg (rho i c f) := rfl

/-- What a chain on `m` inputs starts from: the constant false and the `m` inputs. -/
def Avail0 (m : Nat) (f : Fn) : Prop := f = cF ∨ ∃ i, i < m ∧ f = proj i

theorem rho_avail {n i : Nat} (c : Bool) (hi : i ≤ n) {f : Fn} (hf : Avail0 (n + 1) f) :
    Lit (Avail0 n) (rho i c f) := by
  rcases hf with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl (Or.inl rfl)
  · rcases Nat.lt_trichotomy k i with h | h | h
    · refine Or.inl (Or.inr ⟨k, by omega, ?_⟩)
      funext x; simp [rho, proj, ins, h]
    · subst h
      cases c
      · refine Or.inl (Or.inl ?_); funext x; simp [rho, proj, ins, cF]
      · refine Or.inr (Or.inl ?_); funext x; simp [rho, proj, ins, cF, neg]
    · refine Or.inl (Or.inr ⟨k - 1, by omega, ?_⟩)
      funext x
      have h1 : ¬ k < i := by omega
      have h2 : ¬ k = i := by omega
      simp [rho, proj, ins, h1, h2]

theorem Lit_rho {A A' : Fn → Prop} {i : Nat} {c : Bool} (h : ∀ f, A f → Lit A' (rho i c f)) {f : Fn}
    (hf : Lit A f) : Lit A' (rho i c f) := by
  rcases hf with hf | hf
  · exact h f hf
  · have := (h _ hf).neg
    rw [rho_neg, neg_neg] at this
    exact this

theorem V_rho (i : Nat) (c : Bool) : ∀ (gs : List SGate) {A A' : Fn → Prop},
    (∀ f, A f → Lit A' (rho i c f)) → V A gs → V A' (gs.map (rhoG i c))
  | [], _, _, _, _ => trivial
  | g :: gs, A, A', h, hv => by
    refine ⟨Lit_rho h hv.1, Lit_rho h hv.2.1, V_rho i c gs ?_ hv.2.2⟩
    intro f hf
    rcases hf with hf | rfl
    · exact Lit_mono (fun _ h' => Or.inl (Or.inl h')) (h f hf)
    · exact Or.inl (Or.inr rfl)

theorem End_rho {i : Nat} {c : Bool} {A A' : Fn → Prop} (h : ∀ f, A f → Lit A' (rho i c f))
    {gs : List SGate} {f : Fn} (hf : End A gs f) : Lit (End A' (gs.map (rhoG i c))) (rho i c f) := by
  rcases hf with hf | ⟨k, hk, rfl⟩
  · exact Lit_mono (fun _ h' => Or.inl (Or.inl h')) (h f hf)
  · exact Or.inl (Or.inr ⟨rhoG i c k, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩)

/-! ## The function, and counting -/

/-- How many of the first `m` values of `x` are true. -/
def cnt (m : Nat) (x : Asg) : Nat := ((List.range m).map x).count true

/-- The goal's function on `m` inputs, as a function of an assignment. -/
def F (m r : Nat) : Fn := fun x => sym r ((List.range m).map x)

theorem F_eq (m r : Nat) (x : Asg) : F m r x = r.testBit (cnt m x) := rfl

theorem cnt_succ (m : Nat) (x : Asg) : cnt (m + 1) x = cnt m x + (x m).toNat := by
  unfold cnt
  rw [List.range_succ, List.map_append, List.count_append]
  cases h : x m <;> simp [h]

theorem cnt_congr {m : Nat} {x y : Asg} (h : ∀ j, j < m → x j = y j) : cnt m x = cnt m y := by
  unfold cnt
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem cnt_ins : ∀ (n : Nat) {i : Nat} (c : Bool) (x : Asg), i ≤ n →
    cnt (n + 1) (ins i c x) = cnt n x + c.toNat
  | 0, i, c, x, hi => by
    have : i = 0 := by omega
    subst this
    cases c <;> simp [cnt_succ, cnt, ins]
  | n + 1, i, c, x, hi => by
    rw [cnt_succ]
    by_cases h : i ≤ n
    · have h1 : ¬ n + 1 < i := by omega
      have h2 : ¬ n + 1 = i := by omega
      have e : ins i c x (n + 1) = x n := by simp [ins, h1, h2]
      rw [cnt_ins n c x h, cnt_succ, e]; omega
    · have hi' : i = n + 1 := by omega
      subst hi'
      have e1 : cnt (n + 1) (ins (n + 1) c x) = cnt (n + 1) x := cnt_congr (fun j hj => by simp [ins, hj])
      have e2 : ins (n + 1) c x (n + 1) = c := by simp [ins]
      rw [e1, e2]

theorem rho_F {n i : Nat} (hi : i ≤ n) (r : Nat) (c : Bool) :
    rho i c (F (n + 1) r) = F n (r / 2 ^ c.toNat) := by
  funext x
  show F (n + 1) r (ins i c x) = _
  rw [F_eq, F_eq, cnt_ins n c x hi, Nat.testBit_div_two_pow]

/-- The assignment `x` with the value at place `i` changed to `v`. -/
def upd (x : Asg) (i : Nat) (v : Bool) : Asg := fun j => if j = i then v else x j

theorem cnt_upd : ∀ (m : Nat) (x : Asg) {i : Nat} (v : Bool), i < m →
    cnt m (upd x i v) + (x i).toNat = cnt m x + v.toNat
  | 0, _, _, _, h => by omega
  | m + 1, x, i, v, h => by
    rw [cnt_succ, cnt_succ]
    by_cases h' : i < m
    · have ih := cnt_upd m x v h'
      have hne : ¬ m = i := by omega
      have e : upd x i v m = x m := by simp [upd, hne]
      rw [e]; omega
    · have hi : i = m := by omega
      subst hi
      have e1 : cnt i (upd x i v) = cnt i x := cnt_congr (fun j hj => by
        have hne : ¬ j = i := by omega
        simp [upd, hne])
      have e2 : upd x i v i = v := by simp [upd]
      rw [e1, e2]; omega

def zero : Asg := fun _ => false

theorem cnt_zero (m : Nat) : cnt m zero = 0 := by
  unfold cnt
  rw [List.count_eq_zero]
  simp [zero]

/-- An input or its negation. -/
def lit (i : Nat) (σ : Bool) : Fn := fun x => (x i != σ)

theorem Lit_avail0_cases {m : Nat} {a : Fn} (h : Lit (Avail0 m) a) :
    IsConst a ∨ ∃ i σ, i < m ∧ a = lit i σ := by
  rcases h with (h | ⟨i, hi, h⟩) | (h | ⟨i, hi, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨i, false, hi, by rw [h]; funext x; simp [lit, proj]⟩
  · exact Or.inl (Or.inr (by rw [← neg_neg a, h]))
  · exact Or.inr ⟨i, true, hi, by rw [← neg_neg a, h]; funext x; simp [lit, proj, neg]⟩

/-- A gate that reads one input twice has a value that needs no gate. -/
theorem Lit_val_same {m : Nat} {d : SGate} {i : Nat} {σ τ : Bool} (hi : i < m) (ha : d.a = lit i σ)
    (hb : d.b = lit i τ) : Lit (Avail0 m) d.val := by
  have : d.val = fun x => (fun p => tab d.op (p != σ) (p != τ)) (proj i x) := by
    funext x; simp [SGate.val, ha, hb, lit, proj]
  rw [this]
  exact Lit_unary (Or.inl rfl) (fun p => tab d.op (p != σ) (p != τ)) (Or.inl (Or.inr ⟨i, hi, rfl⟩))

def headOnes (k : Nat) : Asg := fun i => decide (i < k)

theorem cnt_headOnes (m k : Nat) : cnt m (headOnes k) = min m k := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, ih]
    by_cases h : m < k
    · simp [headOnes, h, Nat.min_eq_left (by omega : m ≤ k), Nat.min_eq_left (by omega : m + 1 ≤ k)]
    · simp [headOnes, h, Nat.min_eq_right (by omega : k ≤ m), Nat.min_eq_right (by omega : k ≤ m + 1)]

theorem word_eq {n v w : Nat} (h : ∀ k, k < n → v.testBit k = w.testBit k) :
    v % 2 ^ n = w % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simp [Nat.testBit_mod_two_pow, hk, h k hk]
  · simp [Nat.testBit_mod_two_pow, hk]

theorem change_of_ne {n v : Nat} (h : v % 2 ^ n ≠ v / 2 % 2 ^ n) :
    ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1) := by
  classical
  by_cases hex : ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1)
  · exact hex
  · apply False.elim
    apply h
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two]
    by_cases he : v.testBit k = v.testBit (k + 1)
    · exact he
    · exact False.elim (hex ⟨k, hk, he⟩)

theorem change_lift {n v : Nat} (h : ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1)) :
    ∃ k, k < n + 1 ∧ v.testBit k ≠ v.testBit (k + 1) := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, by omega, he⟩

theorem F_not_lit {m r : Nat} (hm : 2 ≤ m)
    (hr : ∃ k, k < m ∧ r.testBit k ≠ r.testBit (k + 1)) : ¬ Lit (Avail0 m) (F m r) := by
  intro h
  obtain ⟨t, ht, hchange⟩ := hr
  have ep : ∀ k, k ≤ m → F m r (headOnes k) = r.testBit k := by
    intro k hk
    simp [F_eq, cnt_headOnes, Nat.min_eq_right hk]
  have c1 : ∀ k, k < m → cnt m (upd zero k true) = 1 := by
    intro k hk
    have := cnt_upd m zero true hk
    simp [cnt_zero, zero] at this
    exact this
  rcases Lit_avail0_cases h with (h | h) | ⟨k, σ, hk, h⟩
  · have h0 := congrFun h (headOnes t)
    have h1 := congrFun h (headOnes (t + 1))
    rw [ep t (by omega)] at h0
    rw [ep (t + 1) (by omega)] at h1
    exact hchange (h0.trans h1.symm)
  · have h0 := congrFun h (headOnes t)
    have h1 := congrFun h (headOnes (t + 1))
    rw [ep t (by omega)] at h0
    rw [ep (t + 1) (by omega)] at h1
    exact hchange (h0.trans h1.symm)
  · obtain ⟨j, hj, hjk⟩ : ∃ j, j < m ∧ j ≠ k := by
      by_cases h0 : k = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have h1 := congrFun h (upd zero j true)
    have h2 := congrFun h (upd zero k true)
    have hkj : ¬ k = j := fun e => hjk e.symm
    simp [F_eq, c1 j hj, c1 k hk, lit, upd, zero, hkj] at h1 h2
    cases σ <;> simp_all

/-! ## The argument -/

/-- The gate reads input `i`, negated or not. -/
def Reads (i : Nat) (d : SGate) : Prop := (∃ σ, d.a = lit i σ) ∨ (∃ σ, d.b = lit i σ)

theorem rho_lit_self (i : Nat) (c σ : Bool) : IsConst (rho i c (lit i σ)) := by
  have e : rho i c (lit i σ) = fun _ => (c != σ) := by funext x; simp [rho, lit, ins]
  rw [e]
  cases c <;> cases σ
  · left; funext x; rfl
  · right; funext x; rfl
  · right; funext x; rfl
  · left; funext x; rfl

theorem const_of_reads {i : Nat} (c : Bool) {d : SGate} (h : Reads i d) :
    IsConst (rhoG i c d).a ∨ IsConst (rhoG i c d).b := by
  rcases h with ⟨σ, h⟩ | ⟨σ, h⟩
  · left; show IsConst (rho i c d.a); rw [h]; exact rho_lit_self i c σ
  · right; show IsConst (rho i c d.b); rw [h]; exact rho_lit_self i c σ

/-- Two gates read the same input: fix it, and both can go. -/
theorem caseA {n r : Nat} {i : Nat} (hi : i ≤ n) (c : Bool) {g1 d : SGate} {pre post : List SGate}
    (hv : V (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (h1 : Reads i g1) (hd : Reads i d)
    (hF : Lit (End (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (F (n + 1) r)) :
    ∃ gs', gs'.length + 2 ≤ (g1 :: (pre ++ d :: post)).length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat)) := by
  have h0 : ∀ f, Avail0 (n + 1) f → Lit (Avail0 n) (rho i c f) := fun f hf => rho_avail c hi hf
  have hv' := V_rho i c _ h0 hv
  have hF' := Lit_rho (fun f hf => End_rho h0 hf) hF
  rw [rho_F hi r c] at hF'
  rw [List.map_cons, List.map_append, List.map_cons] at hv' hF'
  -- the later gate
  have hv1 : V (Avail0 n) ((rhoG i c g1 :: pre.map (rhoG i c)) ++ rhoG i c d :: post.map (rhoG i c)) := hv'
  have args1 := V_args _ hv1
  have red1 : Lit (End (Avail0 n) (rhoG i c g1 :: pre.map (rhoG i c))) (rhoG i c d).val :=
    Lit_val_of_const (Or.inl (Or.inl rfl)) args1.1 args1.2 (const_of_reads c hd)
  have hv2 := V_delete _ hv1 red1
  have hF2 : Lit (End (Avail0 n) ((rhoG i c g1 :: pre.map (rhoG i c)) ++ post.map (rhoG i c))) _ :=
    Lit_mono (fun f hf => End_delete red1 hf) hF'
  -- the first gate
  have hv3 : V (Avail0 n) ([] ++ rhoG i c g1 :: (pre.map (rhoG i c) ++ post.map (rhoG i c))) := hv2
  have args2 := V_args [] hv3
  have red2 : Lit (End (Avail0 n) []) (rhoG i c g1).val :=
    Lit_val_of_const (Or.inl (Or.inl rfl)) args2.1 args2.2 (const_of_reads c h1)
  have hv4 := V_delete [] hv3 red2
  have hF4 : Lit (End (Avail0 n) ([] ++ (pre.map (rhoG i c) ++ post.map (rhoG i c)))) _ :=
    Lit_mono (fun f hf => End_delete (pre := []) red2 hf) hF2
  refine ⟨pre.map (rhoG i c) ++ post.map (rhoG i c), ?_, hv4, hF4⟩
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

theorem proj_eq_lit (i : Nat) : proj i = lit i false := by funext x; simp [lit, proj]
theorem neg_proj_eq_lit (i : Nat) : neg (proj i) = lit i true := by funext x; simp [lit, proj, neg]

theorem arg_agree {i j : Nat} {x y : Asg} {A : Fn → Prop} {a : Fn}
    (hA : ∀ f, A f → f = proj i ∨ f = proj j ∨ f x = f y) (ha : Lit A a)
    (hi : ¬ ∃ σ, a = lit i σ) (hj : ¬ ∃ σ, a = lit j σ) : a x = a y := by
  rcases ha with ha | ha
  · rcases hA a ha with h | h | h
    · exact absurd ⟨false, h.trans (proj_eq_lit i)⟩ hi
    · exact absurd ⟨false, h.trans (proj_eq_lit j)⟩ hj
    · exact h
  · rcases hA _ ha with h | h | h
    · exact absurd ⟨true, by rw [← neg_neg a, h, neg_proj_eq_lit]⟩ hi
    · exact absurd ⟨true, by rw [← neg_neg a, h, neg_proj_eq_lit]⟩ hj
    · simp only [neg] at h
      cases hx : a x <;> cases hy : a y <;> simp_all

/-- Gates that read neither of two inputs take the same value on two assignments that differ only there,
    once everything they can read does. -/
theorem agree_tail (i j : Nat) (x y : Asg) : ∀ (gs : List SGate) (A : Fn → Prop),
    (∀ f, A f → f = proj i ∨ f = proj j ∨ f x = f y) → V A gs →
    (∀ d, d ∈ gs → ¬ Reads i d ∧ ¬ Reads j d) → ∀ d, d ∈ gs → d.val x = d.val y
  | [], _, _, _, _, d, hd => by cases hd
  | g :: gs, A, hA, hv, hR, d, hd => by
    have hg := hR g List.mem_cons_self
    have ea : g.a x = g.a y := arg_agree hA hv.1 (fun h => hg.1 (Or.inl h)) (fun h => hg.2 (Or.inl h))
    have eb : g.b x = g.b y := arg_agree hA hv.2.1 (fun h => hg.1 (Or.inr h)) (fun h => hg.2 (Or.inr h))
    have eg : g.val x = g.val y := by simp [SGate.val, ea, eb]
    rcases List.mem_cons.mp hd with rfl | hd
    · exact eg
    · refine agree_tail i j x y gs _ ?_ hv.2.2 (fun d hd => hR d (List.mem_cons_of_mem _ hd)) d hd
      intro f hf
      rcases hf with hf | rfl
      · exact hA f hf
      · exact Or.inr (Or.inr eg)

def base (i j : Nat) (x : Asg) : Asg :=
  if i < j then ins j false (ins i false x) else ins i false (ins j false x)

theorem base_properties {n i j : Nat} (hi : i < n + 2) (hj : j < n + 2) (hij : i ≠ j) (x : Asg) :
    cnt (n + 2) (base i j x) = cnt n x ∧ base i j x i = false ∧ base i j x j = false := by
  by_cases h : i < j
  · have hi' : i ≤ n := by omega
    have hj' : j ≤ n + 1 := by omega
    have hji : ¬ j < i := by omega
    simp only [base, if_pos h]
    constructor
    · rw [cnt_ins (n + 1) false (ins i false x) hj', cnt_ins n false x hi']
      simp
    · simp [ins, h, hji]
  · have hj' : j ≤ n := by omega
    have hi' : i ≤ n + 1 := by omega
    have hji : j < i := by omega
    simp only [base, if_neg h]
    constructor
    · rw [cnt_ins (n + 1) false (ins j false x) hi', cnt_ins n false x hj']
      simp
    · simp [ins, h, hji]

def pair (i j : Nat) (x : Asg) (α β : Bool) : Asg := upd (upd (base i j x) i α) j β

theorem cnt_pair {n i j : Nat} (hi : i < n + 2) (hj : j < n + 2) (hij : i ≠ j)
    (x : Asg) (α β : Bool) : cnt (n + 2) (pair i j x α β) = cnt n x + α.toNat + β.toNat := by
  obtain ⟨hcnt, hx, hy⟩ := base_properties hi hj hij x
  have e1 := cnt_upd (n + 2) (base i j x) α hi
  have e2 := cnt_upd (n + 2) (upd (base i j x) i α) β hj
  have hji : j ≠ i := Ne.symm hij
  simp only [hx, Bool.toNat_false, Nat.add_zero, hcnt] at e1
  have e : upd (base i j x) i α j = false := by simp [upd, hji, hy]
  rw [e, e1] at e2
  simpa [pair] using e2

theorem bit_div_four (v k : Nat) : (v / 4).testBit k = v.testBit (k + 2) := by
  simpa using (Nat.testBit_div_two_pow (n := 2) v k)

/-- Three distinct residual profiles cannot be encoded by the one-bit output of the first gate. -/
theorem caseB {n r : Nat} (hn : 2 ≤ n)
    (h01 : r % 2 ^ n ≠ r / 2 % 2 ^ n)
    (h12 : r / 2 % 2 ^ n ≠ r / 4 % 2 ^ n) (h02 : r % 2 ^ n ≠ r / 4 % 2 ^ n)
    {g1 : SGate} {tail : List SGate} {i j : Nat} {σ τ : Bool}
    (hi : i < n + 1) (hj : j < n + 1) (hij : i ≠ j) (ha : g1.a = lit i σ) (hb : g1.b = lit j τ)
    (hv : V (Avail0 (n + 1)) (g1 :: tail)) (hR : ∀ d, d ∈ tail → ¬ Reads i d ∧ ¬ Reads j d)
    (hF : Lit (End (Avail0 (n + 1)) (g1 :: tail)) (F (n + 1) r)) : False := by
  have hnot := F_not_lit (m := n + 1) (by omega) (change_lift (change_of_ne h01))
  have key : ∀ x y : Asg, (∀ k, k ≠ i → k ≠ j → x k = y k) → g1.val x = g1.val y → F (n + 1) r x = F (n + 1) r y := by
    intro x y hxy hg
    have hA : ∀ f, (Avail0 (n + 1) f ∨ f = g1.val) → f = proj i ∨ f = proj j ∨ f x = f y := by
      intro f hf
      rcases hf with (rfl | ⟨k, _, rfl⟩) | rfl
      · exact Or.inr (Or.inr rfl)
      · by_cases h1 : k = i
        · exact Or.inl (by rw [h1])
        · by_cases h2 : k = j
          · exact Or.inr (Or.inl (by rw [h2]))
          · exact Or.inr (Or.inr (hxy k h1 h2))
      · exact Or.inr (Or.inr hg)
    have tl := agree_tail i j x y tail _ hA hv.2.2 hR
    have all : ∀ k, k ∈ g1 :: tail → k.val x = k.val y := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hg
      · exact tl k hk
    rcases hF with (h | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩)
    · exact absurd (Or.inl h) hnot
    · rw [h]; exact all k hk
    · exact absurd (Or.inr h) hnot
    · have := all k hk
      rw [← h] at this
      simp only [neg] at this
      cases hx : F (n + 1) r x <;> cases hy : F (n + 1) r y <;> simp_all
  have hji : j ≠ i := Ne.symm hij
  have gv : ∀ x α β, g1.val (pair i j x α β) = tab g1.op (α != σ) (β != τ) := by
    intro x α β
    simp [SGate.val, ha, hb, lit, pair, upd, hij, hji]
  have off : ∀ x α β α' β' k, k ≠ i → k ≠ j → pair i j x α β k = pair i j x α' β' k := by
    intro x α β α' β' k h1 h2
    simp [pair, upd, h1, h2]
  have E : ∀ (α β α' β' : Bool) (k : Nat), k < n →
      tab g1.op (α != σ) (β != τ) = tab g1.op (α' != σ) (β' != τ) →
      r.testBit (k + α.toNat + β.toNat) = r.testBit (k + α'.toNat + β'.toNat) := by
    intro α β α' β' k hk he
    have e := key (pair i j (headOnes k) α β) (pair i j (headOnes k) α' β')
      (off (headOnes k) α β α' β') (by rw [gv, gv, he])
    have hdim : n - 1 + 2 = n + 1 := by omega
    have cp : ∀ a b, cnt (n + 1) (pair i j (headOnes k) a b) = k + a.toNat + b.toNat := by
      intro a b
      have cp := cnt_pair (n := n - 1) (by omega : i < n - 1 + 2) (by omega : j < n - 1 + 2) hij (headOnes k) a b
      simpa [hdim, cnt_headOnes, Nat.min_eq_right (by omega : k ≤ n - 1)] using cp
    simpa only [F_eq, cp] using e
  let p := tab g1.op (false != σ) (false != τ)
  let q := tab g1.op (true != σ) (false != τ)
  let t := tab g1.op (true != σ) (true != τ)
  have collide : p = q ∨ q = t ∨ p = t := by cases p <;> cases q <;> cases t <;> simp
  rcases collide with he | he | he
  · apply h01
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two]
    simpa using E false false true false k hk he
  · apply h12
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two, bit_div_four]
    simpa [Nat.add_assoc] using E true false true true k hk he
  · apply h02
    apply word_eq
    intro k hk
    rw [bit_div_four]
    simpa [Nat.add_assoc] using E false false true true k hk he

/-- The step, for chains by value. -/
theorem core {n r : Nat} (hn : 2 ≤ n) (h01 : r % 2 ^ n ≠ r / 2 % 2 ^ n)
    (h12 : r / 2 % 2 ^ n ≠ r / 4 % 2 ^ n) (h02 : r % 2 ^ n ≠ r / 4 % 2 ^ n) : ∀ (gs : List SGate), V (Avail0 (n + 1)) gs →
    Lit (End (Avail0 (n + 1)) gs) (F (n + 1) r) → ∀ c : Bool,
    ∃ gs', gs'.length + 2 ≤ gs.length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat))
  | [], _, hF, _ => by
    exfalso
    refine F_not_lit (m := n + 1) (by omega) (change_lift (change_of_ne h01)) ?_
    rcases hF with (h | ⟨k, hk, _⟩) | (h | ⟨k, hk, _⟩)
    · exact Or.inl h
    · cases hk
    · exact Or.inr h
    · cases hk
  | g1 :: tail, hv, hF, c => by
    -- when the first gate's value needs no gate, drop it and use the tail
    have drop : Lit (Avail0 (n + 1)) g1.val → ∃ gs', gs'.length + 2 ≤ (g1 :: tail).length ∧ V (Avail0 n) gs' ∧
        Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat)) := by
      intro hred
      have red : Lit (End (Avail0 (n + 1)) []) g1.val := Lit_mono (fun _ h => Or.inl (Or.inl h)) hred
      have hv0 : V (Avail0 (n + 1)) ([] ++ g1 :: tail) := hv
      have hv' := V_delete [] hv0 red
      have hF' : Lit (End (Avail0 (n + 1)) ([] ++ tail)) (F (n + 1) r) :=
        Lit_mono (fun f hf => End_delete (pre := []) red hf) hF
      obtain ⟨gs', hlen, hv'', hF''⟩ := core hn h01 h12 h02 tail hv' hF' c
      exact ⟨gs', by simp only [List.length_cons]; omega, hv'', hF''⟩
    rcases Lit_avail0_cases hv.1 with ha | ⟨i, σ, hi, ha⟩
    · exact drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inl ha))
    · rcases Lit_avail0_cases hv.2.1 with hb | ⟨j, τ, hj, hb⟩
      · exact drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inr hb))
      · by_cases hij : i = j
        · subst hij
          exact drop (Lit_val_same hi ha hb)
        · by_cases hRi : ∃ d, d ∈ tail ∧ Reads i d
          · obtain ⟨d, hd, hrd⟩ := hRi
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
            exact caseA (by omega) c hv (Or.inl ⟨σ, ha⟩) hrd hF
          · by_cases hRj : ∃ d, d ∈ tail ∧ Reads j d
            · obtain ⟨d, hd, hrd⟩ := hRj
              obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
              exact caseA (by omega) c hv (Or.inr ⟨τ, hb⟩) hrd hF
            · exfalso
              refine caseB hn h01 h12 h02 hi hj hij ha hb hv ?_ hF
              intro d hd
              exact ⟨fun h => hRi ⟨d, hd, h⟩, fun h => hRj ⟨d, hd, h⟩⟩

/-! ## Bridges to the goal's own model -/

/-- The first `m` values of an assignment, as the goal's input list. -/
def inp (m : Nat) (x : Asg) : List Bool := (List.range m).map x

theorem inp_length (m : Nat) (x : Asg) : (inp m x).length = m := by simp [inp]

theorem inp_getD (m : Nat) (x : Asg) (i : Nat) : (inp m x).getD i false = (decide (i < m) && x i) := by
  unfold inp
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

theorem run_cons (g : Gate) (gs : List Gate) (x : List Bool) : run (g :: gs) x = run gs (x ++ [g.eval x]) := rfl

theorem run_snoc (pre : List Gate) (g : Gate) (x : List Bool) :
    run (pre ++ [g]) x = run pre x ++ [g.eval (run pre x)] := by
  simp [run, List.foldl_append]

theorem run_length : ∀ (gs : List Gate) (x : List Bool), (run gs x).length = x.length + gs.length
  | [], x => by simp [run]
  | g :: gs, x => by rw [run_cons, run_length gs]; simp; omega

theorem getD_snoc_ne {w : List Bool} {v : Bool} {i : Nat} (h : i ≠ w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · simp [h1]
  · have h2 : ¬ i < w.length := by omega
    have h3 : w[i]? = none := List.getElem?_eq_none (by omega)
    have e : i - w.length = (i - w.length - 1) + 1 := by omega
    rw [ite_cond_eq_false _ _ (eq_false h2), h3, e]
    simp

theorem getD_snoc_eq (w : List Bool) (v : Bool) : (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

/-- The function a wire of the list circuit computes. -/
def wf (m : Nat) (pre : List Gate) (idx : Nat) : Fn := fun x => (run pre (inp m x)).getD idx false

/-- A gate of the list circuit, as a gate by value. -/
def sgOf (m : Nat) (pre : List Gate) (g : Gate) : SGate := ⟨g.op, wf m pre g.a, wf m pre g.b⟩

theorem wf_snoc_ne (m : Nat) (pre : List Gate) (g : Gate) {idx : Nat} (h : idx ≠ m + pre.length) :
    wf m (pre ++ [g]) idx = wf m pre idx := by
  funext x
  simp only [wf, run_snoc]
  exact getD_snoc_ne (by rw [run_length, inp_length]; exact h)

theorem wf_snoc_eq (m : Nat) (pre : List Gate) (g : Gate) :
    wf m (pre ++ [g]) (m + pre.length) = (sgOf m pre g).val := by
  funext x
  simp only [wf, run_snoc]
  have := getD_snoc_eq (run pre (inp m x)) (g.eval (run pre (inp m x)))
  rw [run_length, inp_length] at this
  rw [this]; rfl

def sem (m : Nat) : List Gate → List Gate → List SGate
  | _, [] => []
  | pre, g :: gl => sgOf m pre g :: sem m (pre ++ [g]) gl

theorem sem_length (m : Nat) : ∀ (gl pre : List Gate), (sem m pre gl).length = gl.length
  | [], _ => rfl
  | g :: gl, pre => by simp [sem, sem_length m gl]

def AvailOf (m : Nat) (pre : List Gate) (f : Fn) : Prop := ∃ idx, f = wf m pre idx

theorem availOf_snoc {m : Nat} {pre : List Gate} {g : Gate} {f : Fn} (h : AvailOf m (pre ++ [g]) f) :
    AvailOf m pre f ∨ f = (sgOf m pre g).val := by
  obtain ⟨idx, rfl⟩ := h
  by_cases e : idx = m + pre.length
  · right; rw [e]; exact wf_snoc_eq m pre g
  · left; exact ⟨idx, wf_snoc_ne m pre g e⟩

theorem V_sem (m : Nat) : ∀ (gl pre : List Gate), V (AvailOf m pre) (sem m pre gl)
  | [], _ => trivial
  | g :: gl, pre => by
    refine ⟨Or.inl ⟨g.a, rfl⟩, Or.inl ⟨g.b, rfl⟩, V_mono _ ?_ (V_sem m gl (pre ++ [g]))⟩
    intro f hf
    exact Or.inl (availOf_snoc hf)

theorem End_sem (m : Nat) : ∀ (gl pre : List Gate) (idx : Nat),
    End (AvailOf m pre) (sem m pre gl) (wf m (pre ++ gl) idx)
  | [], pre, idx => Or.inl ⟨idx, by simp⟩
  | g :: gl, pre, idx => by
    have ih := End_sem m gl (pre ++ [g]) idx
    rw [List.append_assoc, List.singleton_append] at ih
    rcases ih with h | ⟨k, hk, h⟩
    · rcases availOf_snoc h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨sgOf m pre g, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h⟩

theorem availOf_nil {m : Nat} {f : Fn} (h : AvailOf m [] f) : Avail0 m f := by
  obtain ⟨idx, rfl⟩ := h
  by_cases hi : idx < m
  · right
    refine ⟨idx, hi, ?_⟩
    funext x
    show (inp m x).getD idx false = x idx
    rw [inp_getD]; simp [hi]
  · left
    funext x
    show (inp m x).getD idx false = false
    rw [inp_getD]; simp [hi]

/-- Every assignment agrees on its first `m` places with the bits of some number below `2 ^ m`. -/
theorem exists_code : ∀ (m : Nat) (x : Asg), ∃ k, k < 2 ^ m ∧ ∀ i, i < m → k.testBit i = x i
  | 0, _ => ⟨0, by simp, by intro i hi; omega⟩
  | m + 1, x => by
    obtain ⟨k, hk, hb⟩ := exists_code m x
    refine ⟨2 ^ m * (x m).toNat + k, ?_, ?_⟩
    · have h1 : (x m).toNat ≤ 1 := by cases x m <;> simp
      have h2 := Nat.mul_le_mul_left (2 ^ m) h1
      rw [Nat.pow_succ]
      omega
    · intro i hi
      rw [Nat.testBit_two_pow_mul_add _ hk]
      by_cases h : i < m
      · simp [h, hb i h]
      · have e : i = m := by omega
        subst e
        cases x i <;> simp

theorem bridge1 {m r S : Nat} (h : HasSize m (sym r) S) :
    ∃ gs, gs.length ≤ S ∧ V (Avail0 m) gs ∧ Lit (End (Avail0 m) gs) (F m r) := by
  obtain ⟨gl, out, hlen, hc⟩ := h
  refine ⟨sem m [] gl, by rw [sem_length]; exact hlen,
    V_mono _ (fun f hf => Or.inl (availOf_nil hf)) (V_sem m gl []), ?_⟩
  have hw : wf m gl out = F m r := by
    funext x
    obtain ⟨k, hk, hb⟩ := exists_code m x
    have e : bits m k = inp m x := by
      unfold bits inp
      apply List.map_congr_left
      intro i hi
      exact hb i (List.mem_range.mp hi)
    have := hc k hk
    rw [e] at this
    exact this
  have := End_sem m gl [] out
  rw [List.nil_append, hw] at this
  rcases this with h | ⟨k, hk, h⟩
  · exact Or.inl (Or.inl (availOf_nil h))
  · exact Or.inl (Or.inr ⟨k, hk, h⟩)

/-- Each available function sits on a wire of the list circuit built so far, or on a wire that will never exist. -/
def Inv (n T : Nat) (A : Fn → Prop) (pre : List Gate) : Prop :=
  ∀ f, A f → ∃ idx, (idx < n + pre.length ∨ n + T ≤ idx) ∧ ∀ x, (run pre (inp n x)).getD idx false = f x

theorem conv (n T : Nat) : ∀ (gs : List SGate) (A : Fn → Prop) (pre : List Gate),
    pre.length + gs.length ≤ T → V A gs → Inv n T A pre →
    ∃ gl : List Gate, gl.length = gs.length ∧ Inv n T (End A gs) (pre ++ gl)
  | [], A, pre, _, _, hI => by
    refine ⟨[], rfl, ?_⟩
    intro f hf
    rcases hf with hf | ⟨k, hk, _⟩
    · simpa using hI f hf
    · cases hk
  | g :: gs, A, pre, hT, hv, hI => by
    have hT' : pre.length + (gs.length + 1) ≤ T := by simpa using hT
    have arg : ∀ a, Lit A a → ∃ idx σ, (idx < n + pre.length ∨ n + T ≤ idx) ∧
        ∀ x, ((run pre (inp n x)).getD idx false != σ) = a x := by
      intro a ha
      rcases ha with ha | ha
      · obtain ⟨idx, h1, h2⟩ := hI a ha
        exact ⟨idx, false, h1, fun x => by rw [h2 x]; simp⟩
      · obtain ⟨idx, h1, h2⟩ := hI _ ha
        refine ⟨idx, true, h1, fun x => ?_⟩
        have := h2 x
        simp only [neg] at this
        rw [this]; cases a x <;> rfl
    obtain ⟨ia, σa, _, ha⟩ := arg g.a hv.1
    obtain ⟨ib, σb, _, hb⟩ := arg g.b hv.2.1
    have hG : ∀ x, (Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib).eval (run pre (inp n x)) = g.val x := by
      intro x
      show tab (mkOp fun p q => tab g.op (p != σa) (q != σb)) ((run pre (inp n x)).getD ia false)
        ((run pre (inp n x)).getD ib false) = tab g.op (g.a x) (g.b x)
      rw [tab_mkOp, ha x, hb x]
    have hI' : Inv n T (fun f => A f ∨ f = g.val)
        (pre ++ [Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib]) := by
      intro f hf
      rcases hf with hf | rfl
      · obtain ⟨idx, h1, h2⟩ := hI f hf
        refine ⟨idx, ?_, fun x => ?_⟩
        · rcases h1 with h1 | h1
          · left; simp only [List.length_append, List.length_singleton]; omega
          · right; exact h1
        · have hne : idx ≠ (run pre (inp n x)).length := by
            rw [run_length, inp_length]
            rcases h1 with h1 | h1 <;> omega
          rw [run_snoc, getD_snoc_ne hne, h2 x]
      · refine ⟨n + pre.length, by left; simp, fun x => ?_⟩
        rw [run_snoc]
        have := getD_snoc_eq (run pre (inp n x)) ((Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib).eval (run pre (inp n x)))
        rw [run_length, inp_length] at this
        rw [this, hG x]
    obtain ⟨gl, hl, hI''⟩ := conv n T gs _ (pre ++ [Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib])
      (by simp only [List.length_append, List.length_singleton]; omega) hv.2.2 hI'
    refine ⟨Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib :: gl, by simp [hl], ?_⟩
    intro f hf
    have := hI'' f (End_cons.mp hf)
    rwa [List.append_assoc, List.singleton_append] at this

/-- The same gate with its value negated. -/
def negG (k : SGate) : SGate := ⟨mkOp (fun p q => !tab k.op p q), k.a, k.b⟩

theorem negG_val (k : SGate) : (negG k).val = neg k.val := by
  funext x; simp [SGate.val, negG, tab_mkOp, neg]

theorem V_negG : ∀ (pre : List SGate) {A : Fn → Prop} {k : SGate} {post : List SGate},
    V A (pre ++ k :: post) → V A (pre ++ negG k :: post)
  | [], A, k, post, hv => by
    refine ⟨hv.1, hv.2.1, V_mono post ?_ hv.2.2⟩
    intro f hf
    rcases hf with hf | rfl
    · exact Or.inl (Or.inl hf)
    · exact Or.inr (Or.inr (negG_val k).symm)
  | g :: pre, A, k, post, hv => ⟨hv.1, hv.2.1, V_negG pre hv.2.2⟩

theorem bridge2 {n r : Nat} (hn : 2 ≤ n) (hr : ∃ k, k < n ∧ r.testBit k ≠ r.testBit (k + 1)) {gs : List SGate} (hv : V (Avail0 n) gs)
    (hF : Lit (End (Avail0 n) gs) (F n r)) : HasSize n (sym r) gs.length := by
  have pos : ∃ gs', gs'.length = gs.length ∧ V (Avail0 n) gs' ∧ ∃ k, k ∈ gs' ∧ F n r = k.val := by
    rcases hF with (h | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩)
    · exact absurd (Or.inl h) (F_not_lit hn hr)
    · exact ⟨gs, rfl, hv, k, hk, h⟩
    · exact absurd (Or.inr h) (F_not_lit hn hr)
    · obtain ⟨pre, post, rfl⟩ := List.append_of_mem hk
      refine ⟨pre ++ negG k :: post, by simp, V_negG pre hv, negG k, by simp, ?_⟩
      rw [negG_val, ← h, neg_neg]
  obtain ⟨gs', hl, hv', k, hk, hkF⟩ := pos
  have I0 : Inv n gs'.length (Avail0 n) [] := by
    intro f hf
    rcases hf with rfl | ⟨i, hi, rfl⟩
    · refine ⟨n + gs'.length, Or.inr (Nat.le_refl _), fun x => ?_⟩
      have h : ¬ n + gs'.length < n := by omega
      show (inp n x).getD (n + gs'.length) false = false
      rw [inp_getD]; simp [h]
    · refine ⟨i, Or.inl (by simpa using hi), fun x => ?_⟩
      show (inp n x).getD i false = x i
      rw [inp_getD]; simp [hi]
  obtain ⟨gl, hgl, hI⟩ := conv n gs'.length gs' (Avail0 n) [] (by simp) hv' I0
  obtain ⟨idx, _, hidx⟩ := hI (F n r) (Or.inr ⟨k, hk, hkF⟩)
  refine ⟨gl, idx, by rw [hgl, hl]; exact Nat.le_refl _, ?_⟩
  intro c _
  have := hidx (fun i => c.testBit i)
  rw [List.nil_append] at this
  exact this

end KardashevTightProof


open KardashevTightProof in
theorem KardashevTightProof.step : (∀ n v s : Nat, 2 ≤ n →
    v % 2 ^ n ≠ v / 2 % 2 ^ n → v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n → v % 2 ^ n ≠ v / 4 % 2 ^ n →
    HasSize (n + 1) (sym v) (s + 2) →
    HasSize n (sym (v % 2 ^ (n + 1))) s ∧ HasSize n (sym (v / 2)) s) := by
  intro n r s hn h01 h12 h02 h
  obtain ⟨gs, hlen, hv, hF⟩ := bridge1 h
  have C := core hn h01 h12 h02 gs hv hF
  constructor
  · obtain ⟨gs', hl, hv', hF'⟩ := C false
    obtain ⟨gl, out, hgl, hc⟩ := bridge2 hn (change_of_ne h01) hv' (by simpa using hF')
    refine ⟨gl, out, by omega, ?_⟩
    intro k hk
    rw [hc k hk]
    unfold sym ones
    rw [Nat.testBit_mod_two_pow]
    have hcount : (bits n k).count true ≤ n := by
      have := List.count_le_length (a := true) (l := bits n k)
      simpa [bits] using this
    simp [show (bits n k).count true < n + 1 by omega]
  · obtain ⟨gs', hl, hv', hF'⟩ := C true
    have h12' : r / 2 % 2 ^ n ≠ (r / 2) / 2 % 2 ^ n := by
      simpa [Nat.div_div_eq_div_mul] using h12
    obtain ⟨gl, out, hgl, hc⟩ := bridge2 hn (change_of_ne h12') hv' (by simpa using hF')
    exact ⟨gl, out, by omega, hc⟩

namespace KardashevTightProof

theorem near_last {n L : Nat} {f : List Bool → Bool} (hL : 1 ≤ L)
    (low : ¬ HasSize n f (L-1)) {D : List Gate} {out : Nat}
    (leD : D.length ≤ L) (comp : Computes n D out f) :
    D.length = L ∧ out = n+L-1 := by
  have eq : D.length = L := by
    apply Classical.byContradiction
    intro h
    exact low ⟨D,out,by omega,comp⟩
  refine ⟨eq,?_⟩
  obtain ⟨pre,g,rfl⟩ := (List.eq_nil_or_concat D).resolve_left (by intro h; simp [h] at eq; omega)
  simp only [List.length_concat] at eq
  apply Classical.byContradiction
  intro h
  apply low
  refine ⟨pre,out,by omega,?_⟩
  intro k hk
  have H := comp k hk
  have length : (run pre (bits n k)).length = n+pre.length := by rw [run_length]; simp [bits]
  have ne : out ≠ (run pre (bits n k)).length := by omega
  rw [List.concat_eq_append] at H
  change (run (pre ++ [g]) (bits n k)).getD out false = _ at H
  rwa [run_snoc, getD_snoc_ne ne] at H

theorem tight {n L v : Nat} (c : Bool) (C : List Gate) (out : Nat)
    (hn : 2 ≤ n) (hL : 1 ≤ L)
    (h01 : v % 2 ^ n ≠ v / 2 % 2 ^ n) (h12 : v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n)
    (h02 : v % 2 ^ n ≠ v / 4 % 2 ^ n)
    (len : C.length ≤ L + 2) (comp : Computes (n + 1) C out (sym v))
    (low : ¬ HasSize n (sym (if c then v / 2 else v % 2 ^ (n + 1))) (L - 1)) :
    C.length = L + 2 ∧ out = n+1+(L+2)-1 ∧
    (¬ HasSize (n+1) (sym v) (L+1)) ∧
    (∃ D : List Gate, D.length = L ∧ Computes n D (n+L-1) (sym (if c then v/2 else v%2^(n+1)))) ∧
    HasSize n (sym (if c then v%2^(n+1) else v/2)) L := by
  have orig : ¬ HasSize (n+1) (sym v) (L+1) := by
    intro hs
    have small : HasSize (n+1) (sym v) ((L-1)+2) := by
      simpa only [show (L-1)+2=L+1 by omega] using hs
    obtain ⟨a,b⟩ := step n v (L-1) hn h01 h12 h02 small
    cases c <;> exact low (by first | exact a | exact b)
  obtain ⟨hC,ho⟩ := near_last (n:=n+1) (L:=L+2) (by omega) (by simpa using orig) len comp
  obtain ⟨ha,hb⟩ := step n v L hn h01 h12 h02 ⟨C,out,len,comp⟩
  have near : HasSize n (sym (if c then v/2 else v%2^(n+1))) L := by cases c <;> assumption
  obtain ⟨D,o,hlen,hcomp⟩ := near
  obtain ⟨eqD,eqo⟩ := near_last hL low hlen hcomp
  exact ⟨hC,ho,orig,⟨D,eqD,eqo ▸ hcomp⟩,by cases c <;> assumption⟩

#print axioms tight
end KardashevTightProof
namespace KardashevTightProof

theorem restrict_filter (i : Nat) (c : Bool) (keep : SGate → Bool)
    (skip : ∀ g, keep g = false → Reads i g) :
    ∀ (gs : List SGate) {A B : Fn → Prop}, B cF →
      (∀ f, A f → Lit B (rho i c f)) → V A gs →
      V B ((gs.filter keep).map (rhoG i c)) ∧
      ∀ f, End A gs f → Lit (End B ((gs.filter keep).map (rhoG i c))) (rho i c f)
  | [], A, B, hc, h, hv => by
    refine ⟨trivial,?_⟩
    rintro f (hf | ⟨g,hg,_⟩)
    · exact Lit_mono (fun _ z => Or.inl (Or.inl z)) (h _ hf)
    · cases hg
  | g::gs, A, B, hc, h, hv => by
    have ha : Lit B (rhoG i c g).a := Lit_rho h hv.1
    have hb : Lit B (rhoG i c g).b := Lit_rho h hv.2.1
    cases hk : keep g with
    | false =>
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
      have red := Lit_val_of_const hc ha hb (const_of_reads c (skip g hk))
      have ext : ∀ f, (A f ∨ f=g.val) → Lit B (rho i c f) := by
        rintro f (hf | rfl)
        · exact h _ hf
        · exact red
      obtain ⟨valid,last⟩ := restrict_filter i c keep skip gs hc ext hv.2.2
      exact ⟨valid,fun f hf => last f (End_cons.mp hf)⟩
    | true =>
      simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons]
      let Bg := fun f => B f ∨ f=(rhoG i c g).val
      have ext : ∀ f, (A f ∨ f=g.val) → Lit Bg (rho i c f) := by
        rintro f (hf | rfl)
        · exact Lit_mono (fun _ z => Or.inl (Or.inl z)) (h _ hf)
        · exact Or.inl (Or.inr rfl)
      obtain ⟨valid,last⟩ := restrict_filter i c keep skip gs (Or.inl hc : Bg cF) ext hv.2.2
      exact ⟨⟨ha,hb,valid⟩,fun f hf => Lit_mono (fun _ z => Or.inl (End_cons.mpr z)) (last f (End_cons.mp hf))⟩

theorem reduced_circuit {n v i : Nat} (hi : i ≤ n) (c : Bool) (gs : List SGate)
    (keep : SGate → Bool) (skip : ∀ g, keep g = false → Reads i g)
    (hn : 2 ≤ n) (h01 : v % 2 ^ n ≠ v / 2 % 2 ^ n) (h12 : v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n)
    (hv : V (Avail0 (n+1)) gs) (hF : Lit (End (Avail0 (n+1)) gs) (F (n+1) v)) :
    HasSize n (sym (if c then v/2 else v%2^(n+1))) (gs.filter keep).length := by
  obtain ⟨valid,last⟩ := restrict_filter i c keep skip gs (B:=Avail0 n) (Or.inl rfl)
    (fun _ z => rho_avail c hi z) hv
  have result := Lit_rho last hF
  rw [rho_F hi v c] at result
  cases c with
  | false =>
    obtain ⟨D,o,hl,hcomp⟩ := bridge2 hn (change_of_ne h01) valid (by simpa using result)
    refine ⟨D,o,by simpa using hl,?_⟩
    intro k hk
    rw [hcomp k hk]
    unfold sym ones
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.testBit_mod_two_pow]
    have cnt : (bits n k).count true ≤ n := by simpa [bits] using (List.count_le_length (a:=true) (l:=bits n k))
    simp [show (bits n k).count true < n+1 by omega]
  | true =>
    have h12' : v / 2 % 2 ^ n ≠ (v / 2) / 2 % 2 ^ n := by simpa [Nat.div_div_eq_div_mul] using h12
    simpa using bridge2 hn (change_of_ne h12') valid (by simpa using result)

#print axioms reduced_circuit
end KardashevTightProof

namespace KardashevTightProof

theorem tight_first_readers {n L v : Nat} (hn : 2 ≤ n)
    (h01 : v % 2 ^ n ≠ v / 2 % 2 ^ n) (h12 : v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n)
    (h02 : v % 2 ^ n ≠ v / 4 % 2 ^ n)
    (orig : ¬ HasSize (n+1) (sym v) (L+1)) {gs : List SGate}
    (le : gs.length ≤ L+2) (hv : V (Avail0 (n+1)) gs) (hF : Lit (End (Avail0 (n+1)) gs) (F (n+1) v)) :
    ∃ i ≤ n, ∃ g pre d post, gs=g::(pre++d::post) ∧ Reads i g ∧ Reads i d := by
  have hr := change_lift (change_of_ne h01)
  cases gs with
  | nil => exact False.elim (F_not_lit (by omega) hr (Lit_mono (by rintro f (h|⟨e,h',_⟩); exact Or.inl h; cases h') hF))
  | cons g tail =>
    have drop (hred : Lit (Avail0 (n+1)) g.val) : False := by
      have red : Lit (End (Avail0 (n+1)) []) g.val := Lit_mono (fun _ z => Or.inl (Or.inl z)) hred
      have hv' := V_delete [] (d:=g) (post:=tail) hv red
      have hF' : Lit (End (Avail0 (n+1)) tail) (F (n+1) v) := Lit_mono (fun _ z => End_delete (pre:=[]) (d:=g) (post:=tail) red z) hF
      obtain ⟨D,o,hl,comp⟩ := bridge2 (by omega) hr hv' hF'
      apply orig
      exact ⟨D,o,by simp only [List.nil_append, List.length_cons] at hl le; omega,comp⟩
    rcases Lit_avail0_cases hv.1 with ha | ⟨i,s,hi,ha⟩
    · exact (drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inl ha))).elim
    rcases Lit_avail0_cases hv.2.1 with hb | ⟨j,t,hj,hb⟩
    · exact (drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inr hb))).elim
    by_cases hij : i=j
    · subst j; exact (drop (Lit_val_same hi ha hb)).elim
    by_cases Ri : ∃ d ∈ tail, Reads i d
    · obtain ⟨d,hd,hrd⟩ := Ri
      obtain ⟨pre,post,e⟩ := List.append_of_mem hd
      exact ⟨i,by omega,g,pre,d,post,by rw [e],Or.inl ⟨s,ha⟩,hrd⟩
    by_cases Rj : ∃ d ∈ tail, Reads j d
    · obtain ⟨d,hd,hrd⟩ := Rj
      obtain ⟨pre,post,e⟩ := List.append_of_mem hd
      exact ⟨j,by omega,g,pre,d,post,by rw [e],Or.inr ⟨t,hb⟩,hrd⟩
    exact (caseB hn h01 h12 h02 hi hj hij ha hb hv (fun d hd => ⟨fun z => Ri ⟨d,hd,z⟩,fun z => Rj ⟨d,hd,z⟩⟩) hF).elim

noncomputable def tracks (i : Nat) (g : SGate) : Bool := @decide (Reads i g) (Classical.propDecidable _)
@[simp] theorem tracks_iff {i : Nat} {g : SGate} : tracks i g = true ↔ Reads i g := by classical simp [tracks]

theorem tight_two_readers {n L v : Nat} (c : Bool) (C : List Gate) (out : Nat)
    (hn : 2 ≤ n) (hL : 1 ≤ L)
    (h01 : v % 2 ^ n ≠ v / 2 % 2 ^ n) (h12 : v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n)
    (h02 : v % 2 ^ n ≠ v / 4 % 2 ^ n)
    (len : C.length ≤ L + 2) (comp : Computes (n + 1) C out (sym v))
    (low : ¬ HasSize n (sym (if c then v / 2 else v % 2 ^ (n + 1))) (L - 1)) :
    ∃ (gs : List SGate) (i : Nat), i ≤ n ∧ gs.length=L+2 ∧
      V (Avail0 (n+1)) gs ∧ Lit (End (Avail0 (n+1)) gs) (F (n+1) v) ∧
      gs.countP (tracks i) = 2 ∧
      ∃ g pre d post, gs=g::(pre++d::post) ∧ Reads i g ∧ Reads i d := by
  obtain ⟨_,_,orig,_⟩ := tight c C out hn hL h01 h12 h02 len comp low
  obtain ⟨gs,le,hv,hF⟩ := bridge1 (m:=n+1) (by exact ⟨C,out,len,comp⟩ : HasSize (n+1) (sym v) (L+2))
  obtain ⟨i,hi,g,pre,d,post,eq,rg,rd⟩ := tight_first_readers hn h01 h12 h02 orig le hv hF
  let keep := fun x => decide (¬ tracks i x = true)
  have skip : ∀ x, keep x = false → Reads i x := by intro x; simp [keep]
  have small := reduced_circuit hi c gs keep skip hn h01 h12 hv hF
  have minLen : L ≤ (gs.filter keep).length := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨D,o,hl,co⟩ := small
    exact low ⟨D,o,by omega,co⟩
  have split := List.length_eq_countP_add_countP (l:=gs) (tracks i)
  have cf : gs.countP keep = (gs.filter keep).length := List.countP_eq_length_filter
  change gs.length = gs.countP (tracks i) + gs.countP keep at split
  have atLeast : 2 ≤ gs.countP (tracks i) := by
    rw [eq]
    simp only [List.countP_cons, List.countP_append, tracks_iff.mpr rg, tracks_iff.mpr rd, ↓reduceIte]
    omega
  exact ⟨gs,i,hi,by omega,hv,hF,by omega,g,pre,d,post,eq,rg,rd⟩

#print axioms tight_two_readers
end KardashevTightProof

namespace KardashevTightProof

theorem gate_irredundant {m v S : Nat} {gs : List SGate} (hm : 2 ≤ m)
    (change : ∃ k, k < m ∧ v.testBit k ≠ v.testBit (k+1))
    (low : ¬ HasSize m (sym v) (S-1)) (le : gs.length ≤ S)
    (hv : V (Avail0 m) gs) (hF : Lit (End (Avail0 m) gs) (F m v))
    {pre post : List SGate} {g : SGate} (eq : gs=pre++g::post) :
    ¬ Lit (End (Avail0 m) pre) g.val := by
  subst gs
  intro red
  have valid := V_delete pre hv red
  have last := Lit_mono (fun _ z => End_delete (pre:=pre) (post:=post) red z) hF
  obtain ⟨D,o,hl,hc⟩ := bridge2 hm change valid last
  apply low
  exact ⟨D,o,by simp only [List.length_append,List.length_cons] at le hl; omega,hc⟩

theorem no_base {m v S : Nat} {gs : List SGate} (hm : 2 ≤ m)
    (change : ∃ k, k < m ∧ v.testBit k ≠ v.testBit (k+1))
    (low : ¬ HasSize m (sym v) (S-1)) (le : gs.length ≤ S)
    (hv : V (Avail0 m) gs) (hF : Lit (End (Avail0 m) gs) (F m v)) :
    ∀ g ∈ gs, ¬ Lit (Avail0 m) g.val := by
  intro g hg hb
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hg
  exact gate_irredundant hm change low le hv hF eq (Lit_mono (fun _ z => Or.inl (Or.inl z)) hb)

theorem lit_base {m i : Nat} (hi : i<m) (σ : Bool) : Lit (Avail0 m) (lit i σ) := by
  cases σ
  · exact Or.inl (Or.inr ⟨i,hi,(proj_eq_lit i).symm⟩)
  · have h : Lit (Avail0 m) (proj i) := Or.inl (Or.inr ⟨i,hi,rfl⟩)
    rw [← neg_proj_eq_lit]; exact h.neg

def OnlyPrimary (m i : Nat) (pre : List Gate) : Prop :=
  wf m pre i = proj i ∧ ∀ w σ, wf m pre w = lit i σ → w=i

theorem initial_primary {m i : Nat} (hi : i<m) : OnlyPrimary m i [] := by
  constructor
  · funext x
    change (inp m x).getD i false = x i
    rw [inp_getD]; simp [hi]
  · intro w σ hw
    by_cases e : w=i
    · exact e
    · exfalso
      have h0 := congrFun hw (fun _ => false)
      have h1 := congrFun hw (fun j => decide (j=i))
      change (inp m _).getD _ false = _ at h0 h1
      rw [inp_getD] at h0 h1
      cases σ <;> simp_all [lit]

theorem next_primary {m i : Nat} (hi : i<m) {pre : List Gate} {g : Gate} (H : OnlyPrimary m i pre)
    (irr : ¬ Lit (Avail0 m) (sgOf m pre g).val) : OnlyPrimary m i (pre++[g]) := by
  refine ⟨(wf_snoc_ne m pre g (by omega : i ≠ m+pre.length)).trans H.1,?_⟩
  intro w σ hw
  by_cases e : w=m+pre.length
  · rw [e,wf_snoc_eq] at hw
    exact (irr (hw ▸ lit_base hi σ)).elim
  · rw [wf_snoc_ne m pre g e] at hw
    exact H.2 _ _ hw

theorem concrete_reads {m i : Nat} {pre : List Gate} (H : OnlyPrimary m i pre) (g : Gate) :
    Reads i (sgOf m pre g) ↔ g.a=i ∨ g.b=i := by
  constructor
  · rintro (⟨s,ha⟩ | ⟨s,hb⟩)
    · exact Or.inl (H.2 _ _ ha)
    · exact Or.inr (H.2 _ _ hb)
  · rintro (ha | hb)
    · exact Or.inl ⟨false,by change wf m pre g.a = _; rw [ha,H.1,proj_eq_lit]⟩
    · exact Or.inr ⟨false,by change wf m pre g.b = _; rw [hb,H.1,proj_eq_lit]⟩

theorem physical_count {m i : Nat} (hi : i<m) (C pre : List Gate) (H : OnlyPrimary m i pre)
    (irr : ∀ g ∈ sem m pre C, ¬ Lit (Avail0 m) g.val) :
    (sem m pre C).countP (tracks i) = C.countP (fun g => g.a==i || g.b==i) := by
  induction C generalizing pre with
  | nil => rfl
  | cons g C IH =>
    have b : tracks i (sgOf m pre g) = (g.a==i || g.b==i) := by
      apply Bool.eq_iff_iff.mpr
      simp [concrete_reads H]
    have H' := next_primary hi H (irr _ List.mem_cons_self)
    simp only [sem,List.countP_cons,b]
    rw [IH (pre++[g]) H' (fun z hz => irr z (List.mem_cons_of_mem _ hz))]


theorem concrete_sem {m r : Nat} (gl : List Gate) (out : Nat) (hc : Computes m gl out (sym r)) :
    V (Avail0 m) (sem m [] gl) ∧ Lit (End (Avail0 m) (sem m [] gl)) (F m r) := by
  refine ⟨V_mono _ (fun f hf => Or.inl (availOf_nil hf)) (V_sem m gl []), ?_⟩
  have hw : wf m gl out = F m r := by
    funext x
    obtain ⟨k, hk, hb⟩ := exists_code m x
    have e : bits m k = inp m x := by
      unfold bits inp
      apply List.map_congr_left
      intro i hi
      exact hb i (List.mem_range.mp hi)
    have := hc k hk
    rw [e] at this
    exact this
  have := End_sem m gl [] out
  rw [List.nil_append, hw] at this
  rcases this with h | ⟨k, hk, h⟩
  · exact Or.inl (Or.inl (availOf_nil h))
  · exact Or.inl (Or.inr ⟨k, hk, h⟩)
theorem physical_pair {n L v : Nat} (c : Bool) (C : List Gate) (out : Nat)
    (hn : 2 ≤ n) (hL : 1 ≤ L)
    (h01 : v % 2 ^ n ≠ v / 2 % 2 ^ n) (h12 : v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n)
    (h02 : v % 2 ^ n ≠ v / 4 % 2 ^ n)
    (len : C.length ≤ L + 2) (comp : Computes (n + 1) C out (sym v))
    (low : ¬ HasSize n (sym (if c then v / 2 else v % 2 ^ (n + 1))) (L - 1)) :
    ∃ i ≤ n, C.countP (fun g => g.a==i || g.b==i) = 2 ∧
      ∃ first rest, C=first::rest ∧ (first.a=i ∨ first.b=i) := by
  obtain ⟨_,_,orig,_⟩ := tight c C out hn hL h01 h12 h02 len comp low
  let gs := sem (n+1) [] C
  have le : gs.length ≤ L+2 := by simpa [gs,sem_length] using len
  obtain ⟨hv,hF⟩ := concrete_sem C out comp
  obtain ⟨i,hi,g,pre,d,post,eq,rg,rd⟩ := tight_first_readers hn h01 h12 h02 orig le hv hF
  let keep := fun x => decide (¬ tracks i x = true)
  have skip : ∀ x, keep x = false → Reads i x := by intro x; simp [keep]
  have small := reduced_circuit hi c gs keep skip hn h01 h12 hv hF
  have minLen : L ≤ (gs.filter keep).length := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨D,o,hl,co⟩ := small
    exact low ⟨D,o,by omega,co⟩
  have split := List.length_eq_countP_add_countP (l:=gs) (tracks i)
  have cf : gs.countP keep = (gs.filter keep).length := List.countP_eq_length_filter
  change gs.length = gs.countP (tracks i) + gs.countP keep at split
  have atLeast : 2 ≤ gs.countP (tracks i) := by
    rw [eq]
    simp only [List.countP_cons, List.countP_append, tracks_iff.mpr rg, tracks_iff.mpr rd, ↓reduceIte]
    omega
  have irr := no_base (m:=n+1) (S:=L+2) (by omega) (change_lift (change_of_ne h01)) (by simpa using orig) le hv hF
  have p0 := initial_primary (m:=n+1) (i:=i) (by omega)
  have cnt := physical_count (by omega : i<n+1) C [] p0 irr
  refine ⟨i,hi,by change gs.countP (tracks i) = _ at cnt; omega,?_⟩
  cases C with
  | nil => simp [gs,sem] at eq
  | cons a tail =>
    have e : sgOf (n+1) [] a = g := (List.cons.inj eq).1
    exact ⟨a,tail,rfl,(concrete_reads p0 a).mp (e ▸ rg)⟩

#print axioms physical_pair
end KardashevTightProof

namespace KardashevTightProof

theorem sem_append (m : Nat) (pre X Y : List Gate) :
    sem m pre (X++Y)=sem m pre X ++ sem m (pre++X) Y := by
  induction X generalizing pre with
  | nil => simp [sem]
  | cons g X IH => simp [sem,IH,List.append_assoc]

theorem primary_prefix {m i : Nat} (hi : i<m) (prior X : List Gate) (H : OnlyPrimary m i prior)
    (irr : ∀ g ∈ sem m prior X, ¬ Lit (Avail0 m) g.val) : OnlyPrimary m i (prior++X) := by
  induction X generalizing prior with
  | nil => simpa using H
  | cons g X IH =>
    have h := IH (prior++[g]) (next_primary hi H (irr _ List.mem_cons_self))
      (fun z hz => irr z (List.mem_cons_of_mem _ hz))
    simpa [List.append_assoc] using h

theorem face_profile (n v : Nat) (c : Bool) :
    F n (v/2^c.toNat) = F n (if c then v/2 else v%2^(n+1)) := by
  cases c with
  | true => simp
  | false =>
    funext x
    simp only [Bool.toNat_false,Nat.pow_zero,Nat.div_one,Bool.false_eq_true,↓reduceIte]
    rw [F_eq,F_eq,Nat.testBit_mod_two_pow]
    have k : cnt n x ≤ n := by
      induction n with
      | zero => simp [cnt]
      | succ n ih =>
        rw [cnt_succ]
        have e : (x n).toNat ≤ 1 := by cases x n <;> decide
        omega
    simp [show cnt n x < n+1 by omega]

theorem near_change {n v : Nat} (c : Bool)
    (a : v%2^n ≠ v/2%2^n) (b : v/2%2^n ≠ v/4%2^n) :
    ∃ k, k<n ∧ (if c then v/2 else v%2^(n+1)).testBit k ≠ (if c then v/2 else v%2^(n+1)).testBit (k+1) := by
  cases c with
  | true => exact change_of_ne (by simpa [Nat.div_div_eq_div_mul] using b)
  | false =>
    obtain ⟨k,hk,h⟩ := change_of_ne a
    refine ⟨k,hk,?_⟩
    simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_mod_two_pow]
    simpa [show k<n+1 by omega, show k+1<n+1 by omega] using h

theorem surviving_nonconstant {n L v i : Nat} (c : Bool) (C : List Gate) (out : Nat)
    (hn : 2 ≤ n) (hL : 1 ≤ L)
    (h01 : v % 2 ^ n ≠ v / 2 % 2 ^ n) (h12 : v / 2 % 2 ^ n ≠ v / 4 % 2 ^ n)
    (h02 : v % 2 ^ n ≠ v / 4 % 2 ^ n)
    (len : C.length ≤ L + 2) (comp : Computes (n + 1) C out (sym v))
    (low : ¬ HasSize n (sym (if c then v / 2 else v % 2 ^ (n + 1))) (L - 1))
    (hi : i ≤ n) (pair : C.countP (fun g => g.a==i || g.b==i) = 2)
    {pre post : List Gate} {g : Gate} (eq : C=pre++g::post) (a : g.a ≠ i) (b : g.b ≠ i) :
    ¬ IsConst (rho i c (wf (n+1) pre g.a)) ∧ ¬ IsConst (rho i c (wf (n+1) pre g.b)) := by
  obtain ⟨cLen,_,orig,_⟩ := tight c C out hn hL h01 h12 h02 len comp low
  let gs := sem (n+1) [] C
  have le : gs.length ≤ L+2 := by simpa [gs,sem_length] using len
  obtain ⟨hv,hF⟩ := concrete_sem C out comp
  have irr := no_base (m:=n+1) (S:=L+2) (by omega) (change_lift (change_of_ne h01)) (by simpa using orig) le hv hF
  have p0 := initial_primary (m:=n+1) (i:=i) (by omega)
  have cnt := physical_count (by omega : i<n+1) C [] p0 irr
  have gseq : gs = sem (n+1) [] pre ++ sgOf (n+1) pre g :: sem (n+1) (pre++[g]) post := by simp [gs,eq,sem_append,sem]
  have hp : OnlyPrimary (n+1) i pre := by
    apply (show OnlyPrimary (n+1) i ([]++pre) → _ from fun h => h)
    apply primary_prefix (by omega) [] pre p0
    intro z hz
    apply irr
    change z ∈ gs
    rw [gseq]; exact List.mem_append_left _ hz
  let keep := fun x => decide (¬ tracks i x = true)
  have skip : ∀ x, keep x = false → Reads i x := by intro x; simp [keep]
  have kept : keep (sgOf (n+1) pre g) = true := by
    apply decide_eq_true; intro t
    exact ((concrete_reads hp g).mp (tracks_iff.mp t)).elim a b
  let pr := ((sem (n+1) [] pre).filter keep).map (rhoG i c)
  let po := ((sem (n+1) (pre++[g]) post).filter keep).map (rhoG i c)
  let G := rhoG i c (sgOf (n+1) pre g)
  let ds := (gs.filter keep).map (rhoG i c)
  have dsEq : ds=pr++G::po := by simp [ds,gseq,List.filter_cons,kept,pr,po,G]
  have dlen : ds.length = L := by
    have split := List.length_eq_countP_add_countP (l:=gs) (tracks i)
    change gs.length = gs.countP (tracks i) + gs.countP keep at split
    rw [List.countP_eq_length_filter (p:=keep)] at split
    change gs.countP (tracks i) = _ at cnt
    have gl : gs.length = C.length := sem_length _ _ _
    simp only [ds,List.length_map]; omega
  obtain ⟨valid,last⟩ := restrict_filter i c keep skip gs (B:=Avail0 n) (Or.inl rfl) (fun _ z => rho_avail c hi z) hv
  have result := Lit_rho last hF
  rw [rho_F hi v c,face_profile n v c] at result
  have ir := gate_irredundant hn (near_change c h01 h12) low (Nat.le_of_eq dlen) valid result dsEq
  have valid' : V (Avail0 n) (pr++G::po) := dsEq ▸ valid
  obtain ⟨ha,hb⟩ := V_args pr valid'
  exact ⟨fun h => ir (Lit_val_of_const (Or.inl (Or.inl rfl)) ha hb (Or.inl h)),
         fun h => ir (Lit_val_of_const (Or.inl (Or.inl rfl)) ha hb (Or.inr h))⟩

#print axioms surviving_nonconstant
end KardashevTightProof

theorem Tap.tight_two_readers : Tap.tight_two_readers.Statement := by
  intro n L v c C out hn hL a b d len comp low
  obtain ⟨size,output,_⟩ := KardashevTightProof.tight c C out hn hL a b d len comp low
  obtain ⟨i,hi,pair,first⟩ := KardashevTightProof.physical_pair c C out hn hL a b d len comp low
  refine ⟨size,output,i,hi,pair,first,?_⟩
  intro pre gate post eq ha hb w hw
  have H := KardashevTightProof.surviving_nonconstant c C out hn hL a b d len comp low hi pair eq ha hb
  rintro ⟨z,hz⟩
  have F : KardashevTightProof.IsConst (KardashevTightProof.rho i c (KardashevTightProof.wf (n+1) pre w)) := by
    cases z
    · exact Or.inl (funext hz)
    · exact Or.inr (funext hz)
  rcases hw with rfl | rfl
  · exact H.1 F
  · exact H.2 F

open Mod3

namespace KardashevTwoTapRender

structure Unary where
  lo : Bool
  hi : Bool
deriving DecidableEq

def Unary.act (u : Unary) (x : Bool) := if x then u.hi else u.lo
def identity : Unary := ⟨false,true⟩
theorem identity_act (x : Bool) : identity.act x = x := by cases x <;> rfl

structure Mark where
  wire : Nat
  action : Unary
deriving DecidableEq

def applySite (site : Option Mark) (w : Nat) (x : Bool) : Bool :=
  match site with
  | none => x
  | some m => if m.wire = w then m.action.act x else x

def positions (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (positions f k) ||| (if f k then 2^k else 0)

theorem positions_bit (f : Nat → Bool) (bound p : Nat) :
    (positions f bound).testBit p = (decide (p < bound) && f p) := by
  induction bound with
  | zero => simp [positions]
  | succ k ih =>
    rw [positions,Nat.testBit_or,ih]
    cases h : f k <;> by_cases e : p=k <;> by_cases lt : p<k <;>
      simp_all [Nat.testBit_two_pow,show p < k+1 ↔ p<k ∨ p=k by omega] <;> grind

def Mark.asTap (m : Mark) (site : Nat → Option Mark) (bound : Nat) : Tap :=
  let mask := positions (fun k => decide (site k = some m)) bound
  ⟨m.wire, if m.action = identity then 0 else mask,
    if m.action.lo then (if m.action.hi then 1 else 2) else 0⟩

theorem one (m : Mark) (site : Nat → Option Mark) (bound p w : Nat) (v deflt : Bool)
    (hp : p < bound) :
    (if (m.asTap site bound).wire = w ∧ (m.asTap site bound).places.testBit p = true then
       (m.asTap site bound).see v else deflt) =
    (if site p = some m ∧ m.wire=w ∧ m.action ≠ identity then m.action.act v else deflt) := by
  rcases m with ⟨a,⟨lo,hi⟩⟩
  cases lo <;> cases hi <;> cases v <;>
    simp [Mark.asTap,positions_bit,hp,identity,Unary.act,Tap.see] <;> grind

theorem pair (a b : Mark) (site : Nat → Option Mark) (bound : Nat)
    (cover : ∀ p, p < bound → ∀ x, site p = some x → x=a ∨ x=b) :
    ∃ t1 t2 : Tap, ∀ p, p<bound → ∀ w z, readAt [t1,t2] p w z = applySite (site p) w z := by
  refine ⟨a.asTap site bound,b.asTap site bound,?_⟩
  intro p hp w z
  simp only [readAt]
  rw [one b site bound p w z z hp, one a site bound p w z _ hp]
  cases hs : site p with
  | none => simp [applySite]
  | some m =>
    obtain rfl | rfl := cover p hp _ hs
    all_goals
      simp only [Option.some.injEq,applySite]
      by_cases h : m.action = identity
      · simp_all [identity_act] <;> grind
      · grind

end KardashevTwoTapRender

namespace KardashevTwoTapRender
structure Node where
  g : Gate
  left : Option Mark
  right : Option Mark

def Node.eval (d : Node) (ws : List Bool) : Bool :=
  d.g.op.testBit (2*(applySite d.left d.g.a (ws.getD d.g.a false)).toNat+
    (applySite d.right d.g.b (ws.getD d.g.b false)).toNat)

def routed (ds : List Node) (ws : List Bool) : List Bool := ds.foldl (fun s g => s++[g.eval s]) ws

def layout (z : Option Mark) : List Node → Nat → Option Mark
  | [],0 => z
  | [],_+1 => none
  | g::_,0 => g.left
  | g::_,1 => g.right
  | _::ds,p+2 => layout z ds p

theorem layout_output (z : Option Mark) (ds : List Node) : layout z ds (2*ds.length)=z := by
  induction ds with
  | nil => rfl
  | cons g ds ih =>
    change layout z (g::ds) (2*(ds.length+1))=_
    rwa [show 2*(ds.length+1)=2*ds.length+2 by omega]

theorem execute {z : Option Mark} (ds : List Node) (i : Nat) (ws : List Bool) (ts : List Tap)
    (H : ∀ p, p<2*ds.length → ∀ w v, readAt ts (2*i+p) w v = applySite (layout z ds p) w v) :
    runTappedFrom ts i (ds.map Node.g) ws = routed ds ws := by
  induction ds generalizing i ws with
  | nil => rfl
  | cons d ds IH =>
    have ha := H 0 (by simp <;> omega) d.g.a (ws.getD d.g.a false)
    have hb := H 1 (by simp <;> omega) d.g.b (ws.getD d.g.b false)
    have gate : d.g.evalTapped ts i ws = d.eval ws := by
      unfold Gate.evalTapped Node.eval
      simp only [Nat.add_zero,layout] at ha hb
      rw [ha,hb]
    change runTappedFrom ts (i+1) (List.map Node.g ds) (ws++[d.g.evalTapped ts i ws]) =
      routed ds (ws++[d.eval ws])
    rw [gate]
    apply IH
    intro p hp w v
    have h := H (p+2) (by simp <;> omega) w v
    simpa only [layout, show 2*(i+1)+p=2*i+(p+2) by omega] using h

def covered (a b : Mark) (z : Option Mark) : Prop := ∀ m, z=some m → m=a ∨ m=b

theorem layout_covered (a b : Mark) {z : Option Mark} (hz : covered a b z)
    (ds : List Node) (h : ∀ d ∈ ds, covered a b d.left ∧ covered a b d.right)
    (p : Nat) : covered a b (layout z ds p) := by
  induction ds generalizing p with
  | nil => cases p with
    | zero => exact hz
    | succ p => simp [covered,layout]
  | cons d ds ih =>
    cases p with
    | zero => exact (h d List.mem_cons_self).1
    | succ p =>
      cases p with
      | zero => exact (h d List.mem_cons_self).2
      | succ p => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) p

theorem realize {a b : Mark} {z : Option Mark} {w : Nat} (ds : List Node)
    (hz : covered a b z) (h : ∀ d ∈ ds, covered a b d.left ∧ covered a b d.right) :
    ∃ t1 t2 : Tap, ∀ xs, valueTapped [t1,t2] (ds.map Node.g) w xs =
      applySite z w ((routed ds xs).getD w false) := by
  obtain ⟨t1,t2,F⟩ := pair a b (layout z ds) (2*ds.length+1) (fun p _ => layout_covered a b hz ds h p)
  refine ⟨t1,t2,?_⟩
  intro xs
  have ex := execute (z:=z) ds 0 xs [t1,t2] (fun p hp w v => by simpa using F p (by omega) w v)
  simp only [valueTapped,List.length_map,ex]
  rw [F _ (by omega),layout_output]
end KardashevTwoTapRender

namespace KardashevTwoTapRender

def Unary.ofFun (f : Bool → Bool) : Unary := ⟨f false,f true⟩
@[simp] theorem ofFun_act (f : Bool → Bool) (z : Bool) : (Unary.ofFun f).act z = f z := by cases z <;> rfl

inductive Ref
  | bad (bit : Bool)
  | wire (idx : Nat) (phase : Bool) (tag : Option Mark)

def known (marks : List Mark) : Option Mark → Prop
  | none => True
  | some m => m ∈ marks

def fits (idx : Nat) : Option Mark → Prop
  | none => True
  | some m => m.wire=idx

abbrev Row := Nat → Bool
abbrev Signal := Row → Bool

def Good (near far : Row → List Bool) (bound : Nat) (marks : List Mark)
    (a b : Signal) : Ref → Prop
  | .bad e => ∀ x, a x=e
  | .wire j s m => j<bound ∧ fits j m ∧ known marks m ∧
    (∀ x, a x = ((near x).getD j false != s)) ∧
    (∀ x, b x = (applySite m j ((far x).getD j false) != s))

theorem known_mono {A B : List Mark} (H : ∀ m ∈ A, m ∈ B) {s : Option Mark} (h : known A s) : known B s := by
  cases s with
  | none => trivial
  | some m => exact H m h

theorem good_mono {near far near' far' : Row → List Bool} {n n' : Nat} {ms ms' : List Mark}
    {a b : Signal} {r : Ref} (h : Good near far n ms a b r) (le : n ≤ n')
    (kn : ∀ m ∈ ms, m ∈ ms') (hn : ∀ w, w<n → ∀ x, (near' x).getD w false=(near x).getD w false)
    (hf : ∀ w, w<n → ∀ x, (far' x).getD w false=(far x).getD w false) :
    Good near' far' n' ms' a b r := by
  cases r with
  | bad e => exact h
  | wire j s m =>
    obtain ⟨hj,fit,hk,na,fa⟩ := h
    exact ⟨by omega,fit,known_mono kn hk,fun x => by rw [hn j hj]; exact na x,
        fun x => by rw [hf j hj]; exact fa x⟩

/-- The possible new substitution is a property of the removed gate, shared by every future read of it. -/
theorem forward {near far : Row → List Bool} {n : Nat} {ms : List Mark}
    {a b : Signal} {r : Ref} (h : Good near far n ms a b r) (on off : Bool → Bool) :
    ∃ (extra : List Mark) (r' : Ref), extra.length ≤ 1 ∧
      Good near far n (extra++ms) (fun x => on (a x)) (fun x => off (b x)) r' := by
  cases r with
  | bad e => exact ⟨[],.bad (on e),by decide,fun x => congrArg on (h x)⟩
  | wire j s m =>
    obtain ⟨hj,fit,hk,na,fa⟩ := h
    let normal := fun x : Bool => on (x != s)
    by_cases flat : normal false = normal true
    · refine ⟨[],.bad (normal false),by decide,?_⟩
      intro x
      change on (a x) = _
      rw [na]
      change normal ((near x).getD j false)=_
      cases (near x).getD j false
      · rfl
      · exact flat.symm
    · let phase := normal false
      let chem := Unary.ofFun (fun x => (off (applySite m j x != s) != phase))
      let e : Mark := ⟨j,chem⟩
      refine ⟨[e],.wire j phase (some e),by simp,hj,rfl,List.mem_cons_self,?_,?_⟩
      · intro x
        change on (a x) = _
        rw [na]
        change normal ((near x).getD j false) = (_ != normal false)
        cases u : (near x).getD j false <;> cases h0 : normal false <;> cases h1 : normal true <;> simp_all
      · intro x
        change off (b x) = _
        rw [fa]
        simp [applySite,e,chem,ofFun_act]

end KardashevTwoTapRender

namespace KardashevTwoTapRender
def table (op : Nat) (a b : Bool) := op.testBit (2*a.toNat+b.toNat)

-- Truth-table construction as in Excelsior's Apache-2.0 proof of Sym.step.
def code (f : Bool → Bool → Bool) : Nat :=
  (f false false).toNat + 2*(f false true).toNat + 4*(f true false).toNat + 8*(f true true).toNat

theorem table_code (f : Bool → Bool → Bool) (a b : Bool) : table (code f) a b=f a b := by
  unfold table code
  cases a <;> cases b <;>
    (generalize f false false = a; generalize f false true = b
     generalize f true false = c; generalize f true true = d
     cases a <;> cases b <;> cases c <;> cases d <;> decide)

def inp (n : Nat) (x : Row) := (List.range n).map x
def insert (i : Nat) (c : Bool) (x : Row) (j : Nat) := if j<i then x j else if j=i then c else x (j-1)

def source (n i : Nat) (c : Bool) (pre : List Gate) (w : Nat) (x : Row) :=
  (run pre (inp (n+1) (insert i c x))).getD w false

def nearWs (n : Nat) (ds : List Node) (x : Row) := run (ds.map Node.g) (inp n x)
def farWs (n : Nat) (ds : List Node) (x : Row) := routed ds (inp n x)

theorem inpD (m : Nat) (x : Row) (i : Nat) : (inp m x).getD i false=(decide (i<m) && x i) := by
  simp [inp,List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h : i<m <;> simp [List.getElem?_range,h]

theorem run_length' (gs : List Gate) (x : List Bool) : (run gs x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (x++[g.eval x])).length=_
    rw [ih]; simp; omega

theorem routed_length (ds : List Node) (x : List Bool) : (routed ds x).length = x.length+ds.length := by
  induction ds generalizing x with
  | nil => simp [routed]
  | cons g ds ih =>
    change (routed ds (x++[g.eval x])).length=_
    rw [ih]; simp; omega

theorem source_snoc (n i : Nat) (c : Bool) (pre : List Gate) (g : Gate) (w : Nat) (x : Row) :
    source n i c (pre++[g]) w x = if w=n+1+pre.length then
      table g.op (source n i c pre g.a x) (source n i c pre g.b x) else source n i c pre w x := by
  let l := run pre (inp (n+1) (insert i c x))
  have len : l.length=n+1+pre.length := by simp [l,run_length',inp]
  have e : run (pre++[g]) (inp (n+1) (insert i c x)) = l++[g.eval l] := by simp [l,run,List.foldl_append]
  unfold source; rw [e]
  change (l++[g.eval l]).getD w false = if w=_ then g.eval l else l.getD w false
  rw [←len]
  by_cases h : w=l.length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_append]
  · by_cases lt : w<l.length
    · simp [h,List.getD_eq_getElem?_getD,List.getElem?_append,lt]
    · have gt : l.length<w := by omega
      have f : w-l.length = (w-l.length-1)+1 := by omega
      simp only [if_neg h,List.getD_eq_getElem?_getD,List.getElem?_append,if_neg lt]
      have nil : l[w]? = none := List.getElem?_eq_none (by omega)
      rw [nil,f]
      simp

theorem lastInduction {α : Type} {P : List α → Prop} (s : List α) (nil : P [])
    (snoc : ∀ s e, P s → P (s++[e])) : P s := by
  have aux (t : List α) : P t.reverse := by
    induction t with
    | nil => exact nil
    | cons a t ih => simpa using snoc t.reverse a ih
  simpa using aux s.reverse

theorem source_selected (n i : Nat) (hi : i≤n) (c : Bool) (pre : List Gate) :
    ∀ x, source n i c pre i x = c := by
  induction pre using lastInduction with
  | nil => intro x; change (inp (n+1) (insert i c x)).getD i false=c; rw [inpD]; simp [insert,show i<n+1 by omega]
  | snoc pre g ih => intro x; rw [source_snoc]; simp [show i ≠ n+1+pre.length by omega,ih]

def Consistent (n i : Nat) (c : Bool) (pre : List Gate) (ds : List Node) (ms : List Mark) (refs : Nat → Ref) : Prop :=
  ∀ w, Good (nearWs n ds) (farWs n ds) (n+ds.length) ms (source n i c pre w) (source n i (!c) pre w) (refs w)

def baseRef (n i : Nat) (c : Bool) (w : Nat) : Ref :=
  if w ≥ n+1 then .bad false else if w=i then .bad c else .wire (if w<i then w else w-1) false none

theorem base_ok (n i : Nat) (hi : i≤n) (c : Bool) : Consistent n i c [] [] [] (baseRef n i c) := by
  intro w
  unfold baseRef
  split
  · rename_i h
    intro x; change (inp (n+1) (insert i c x)).getD w false=false; rw [inpD]; simp [show ¬w<n+1 by omega]
  split
  · rename_i e; subst w; exact source_selected n i hi c []
  rename_i ne
  have hw : w<n+1 := by omega
  have j : (if w<i then w else w-1)<n := by split <;> omega
  refine ⟨by simpa using j,trivial,trivial,?_,?_⟩
  all_goals
    intro x
    change (inp (n+1) (insert i _ x)).getD w false = _
    simp only [nearWs,farWs,routed,run,List.map_nil,List.foldl_nil,applySite,Bool.bne_false,inpD,
      decide_eq_true hw,decide_eq_true j,Bool.true_and]
    by_cases h : w<i <;> simp [insert,h,ne]
end KardashevTwoTapRender

namespace KardashevTwoTapRender

def Masked (ms : List Mark) (ds : List Node) : Prop :=
  ∀ d ∈ ds, fits d.g.a d.left ∧ fits d.g.b d.right ∧ known ms d.left ∧ known ms d.right

def Wired (n : Nat) (ds : List Node) : Prop :=
  ∀ k d, ds[k]?=some d → d.g.a<n+k ∧ d.g.b<n+k

theorem Wired.nil {n : Nat} : Wired n [] := by intro k d h; simp at h

theorem Wired.snoc {n : Nat} {ds : List Node} (d : Node) (old : Wired n ds)
    (ha : d.g.a<n+ds.length) (hb : d.g.b<n+ds.length) : Wired n (ds++[d]) := by
  intro k e h
  by_cases lt : k<ds.length
  · rw [List.getElem?_append_left lt] at h
    exact old _ _ h
  · rw [List.getElem?_append_right (by omega)] at h
    cases eq : k-ds.length with
    | zero =>
      simp [eq] at h
      subst e
      have e : k=ds.length := by omega
      simpa [e] using And.intro ha hb
    | succ j => simp [eq] at h

theorem Wired.prefix {n : Nat} {ds tail : List Node} (w : Wired n (ds++tail)) : Wired n ds := by
  intro k d h
  have lt : k<ds.length := by
    apply Classical.byContradiction; intro he
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  apply w k d
  rwa [List.getElem?_append_left lt]

theorem masked_more {ms ds} (H : Masked ms ds) (extra : List Mark) : Masked (extra++ms) ds := by
  intro d hd
  obtain ⟨a,b,l,r⟩ := H d hd
  exact ⟨a,b,known_mono (fun _ => List.mem_append_right _) l,known_mono (fun _ => List.mem_append_right _) r⟩

theorem masked_snoc {ms ds} (H : Masked ms ds) (d : Node) (ha : fits d.g.a d.left) (hb : fits d.g.b d.right)
    (hl : known ms d.left) (hr : known ms d.right) : Masked ms (ds++[d]) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact H _ hv
  · have eq : v=d := List.mem_singleton.mp hv; subst v; exact ⟨ha,hb,hl,hr⟩

theorem good_eq {nw fw : Row → List Bool} {N ms a b r} {a' b' : Signal}
    (h : Good nw fw N ms a b r) (na : ∀ x,a' x=a x) (fa : ∀ x,b' x=b x) : Good nw fw N ms a' b' r := by
  rw [funext na,funext fa];exact h

def assign (w : Nat) (v : Ref) (refs : Nat → Ref) (j : Nat) := if j=w then v else refs j

theorem next_consistent {n i : Nat} {c : Bool} {pre : List Gate} {ds : List Node} {ms : List Mark} {refs : Nat → Ref}
    (g : Gate) (new : Ref) (old : Consistent n i c pre ds ms refs)
    (H : Good (nearWs n ds) (farWs n ds) (n+ds.length) ms
      (fun x => table g.op (source n i c pre g.a x) (source n i c pre g.b x))
      (fun x => table g.op (source n i (!c) pre g.a x) (source n i (!c) pre g.b x)) new) :
    Consistent n i c (pre++[g]) ds ms (assign (n+1+pre.length) new refs) := by
  intro w
  by_cases e : w=n+1+pre.length
  · subst w; simp only [assign,if_pos rfl]
    exact good_eq H (fun x => by rw [source_snoc,if_pos rfl]) (fun x => by rw [source_snoc,if_pos rfl])
  · simp only [assign,if_neg e]
    exact good_eq (old w) (fun x => by rw [source_snoc,if_neg e]) (fun x => by rw [source_snoc,if_neg e])

theorem omit_reader {n i : Nat} {c : Bool} {pre : List Gate} {ds : List Node} {ms refs}
    (g : Gate) (hi : i≤n) (old : Consistent n i c pre ds ms refs) (sel : g.a=i ∨ g.b=i) :
    ∃ (extra : List Mark) (newrefs : Nat → Ref), extra.length ≤ 1 ∧ Consistent n i c (pre++[g]) ds (extra++ms) newrefs := by
  have step (w : Nat) (on off : Bool → Bool)
      (onEq : ∀ x,table g.op (source n i c pre g.a x) (source n i c pre g.b x)=on (source n i c pre w x))
      (offEq : ∀ x,table g.op (source n i (!c) pre g.a x) (source n i (!c) pre g.b x)=off (source n i (!c) pre w x)) :
      ∃ (extra : List Mark) (newrefs : Nat → Ref), extra.length ≤ 1 ∧ Consistent n i c (pre++[g]) ds (extra++ms) newrefs := by
    obtain ⟨extra,r,le,ok⟩ := forward (old w) on off
    refine ⟨extra,assign (n+1+pre.length) r refs,le,next_consistent (refs:=refs) g r ?_ (good_eq ok onEq offEq)⟩
    intro j
    exact good_mono (old j) (Nat.le_refl _) (fun _ => List.mem_append_right _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rcases sel with ha | hb
  · exact step g.b (table g.op c) (table g.op (!c)) (fun x => by rw [ha,source_selected _ _ hi])
      (fun x => by rw [ha,source_selected _ _ hi])
  · exact step g.a (fun x => table g.op x c) (fun x => table g.op x (!c)) (fun x => by rw [hb,source_selected _ _ hi])
      (fun x => by rw [hb,source_selected _ _ hi])

theorem nearWs_snoc (n : Nat) (ds : List Node) (d : Node) (x : Row) :
    nearWs n (ds++[d]) x = nearWs n ds x ++ [d.g.eval (nearWs n ds x)] := by
  simp [nearWs,run,List.foldl_append]
theorem farWs_snoc (n : Nat) (ds : List Node) (d : Node) (x : Row) :
    farWs n (ds++[d]) x = farWs n ds x ++ [d.eval (farWs n ds x)] := by
  simp [farWs,routed,List.foldl_append]

theorem nearWs_len (n : Nat) (ds : List Node) (x : Row) : (nearWs n ds x).length=n+ds.length := by
  simp [nearWs,run_length',inp]
theorem farWs_len (n : Nat) (ds : List Node) (x : Row) : (farWs n ds x).length=n+ds.length := by
  simp [farWs,routed_length,inp]

theorem read_before {w : Nat} {xs : List Bool} (b : Bool) (lt : w<xs.length) :
    (xs++[b]).getD w false=xs.getD w false := by simp [List.getD_eq_getElem?_getD,List.getElem?_append,lt]
theorem read_last (xs : List Bool) (b : Bool) : (xs++[b]).getD xs.length false=b := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append]

theorem keep_refs {n i c pre ds ms refs} (old : Consistent n i c pre ds ms refs) (d : Node) :
    Consistent n i c pre (ds++[d]) ms refs := by
  intro w
  apply good_mono (old w) (by simp) (fun _ z => z)
  · intro j hj x; rw [nearWs_snoc,read_before _ (by rwa [nearWs_len])]
  · intro j hj x; rw [farWs_snoc,read_before _ (by rwa [farWs_len])]

theorem as_wire {n i c pre ds ms refs w} (old : Consistent n i c pre ds ms refs)
    (regular : ¬ ∃ b, ∀ x, source n i c pre w x=b) :
    ∃ j s m, refs w=.wire j s m ∧ j<n+ds.length ∧ fits j m ∧ known ms m ∧
      (∀ x, source n i c pre w x=((nearWs n ds x).getD j false != s)) ∧
      (∀ x, source n i (!c) pre w x=(applySite m j ((farWs n ds x).getD j false) != s)) := by
  have H := old w
  cases hr : refs w with
  | bad e => rw [hr] at H;exact (regular ⟨e,H⟩).elim
  | wire j s m => rw [hr] at H; exact ⟨j,s,m,rfl,H⟩

end KardashevTwoTapRender

namespace KardashevTwoTapRender
theorem keep_gate {n i c pre ds ms refs} (old : Consistent n i c pre ds ms refs) (g : Gate)
    (regA : ¬ ∃ b, ∀ x, source n i c pre g.a x=b) (regB : ¬ ∃ b, ∀ x, source n i c pre g.b x=b)
    (wired : Wired n ds) (masked : Masked ms ds) :
    ∃ (d : Node) (newrefs : Nat → Ref), Wired n (ds++[d]) ∧ Masked ms (ds++[d]) ∧
      Consistent n i c (pre++[g]) (ds++[d]) ms newrefs := by
  obtain ⟨a,sa,ma,_,ha,fa,ka,na,va⟩ := as_wire old regA
  obtain ⟨b,sb,mb,_,hb,fb,kb,nb,vb⟩ := as_wire old regB
  let f := fun u v : Bool => table g.op (u != sa) (v != sb)
  let d : Node := ⟨⟨code f,a,b⟩,ma,mb⟩
  let r : Ref := .wire (n+ds.length) false none
  refine ⟨d,assign (n+1+pre.length) r refs,Wired.snoc d wired ha hb,masked_snoc masked d fa fb ka kb,?_⟩
  apply next_consistent g r (keep_refs old d)
  refine ⟨by simp,trivial,trivial,?_,?_⟩
  · intro x
    change table g.op _ _ = ((nearWs n (ds++[d]) x).getD (n+ds.length) false != false)
    rw [na,nb,nearWs_snoc,← nearWs_len n ds x,read_last]
    simp only [Bool.bne_false]
    change _ = table (code f) _ _
    exact (table_code f _ _).symm
  · intro x
    change table g.op _ _ = ((farWs n (ds++[d]) x).getD (n+ds.length) false != false)
    rw [va,vb,farWs_snoc,← farWs_len n ds x,read_last]
    simp only [Bool.bne_false]
    change _ = table (code f) _ _
    exact (table_code f _ _).symm

def reader (i : Nat) (g : Gate) : Bool := g.a==i || g.b==i

def regularFrom (n i : Nat) (c : Bool) (C : List Gate) : Prop :=
  ∀ pre g post, C=pre++g::post → g.a≠i → g.b≠i →
    (¬ ∃ b, ∀ x, source n i c pre g.a x=b) ∧ (¬ ∃ b, ∀ x, source n i c pre g.b x=b)

theorem compileAll {n i : Nat} (hi : i≤n) (c : Bool) (C : List Gate) (reg : regularFrom n i c C) :
    ∃ ds ms refs, ds.length+C.countP (reader i)=C.length ∧ ms.length≤C.countP (reader i) ∧
      Wired n ds ∧ Masked ms ds ∧ Consistent n i c C ds ms refs := by
  have loop (pre tail : List Gate) (decomp : C=pre++tail) (ds : List Node) (ms : List Mark) (refs : Nat → Ref)
      (cnt : ds.length+pre.countP (reader i)=pre.length) (num : ms.length ≤ pre.countP (reader i))
      (wire : Wired n ds) (mask : Masked ms ds) (ok : Consistent n i c pre ds ms refs) :
      ∃ ds' ms' refs', ds'.length+C.countP (reader i)=C.length ∧ ms'.length≤C.countP (reader i) ∧
        Wired n ds' ∧ Masked ms' ds' ∧ Consistent n i c C ds' ms' refs' := by
    induction tail generalizing pre ds ms refs with
    | nil =>
      have e : C=pre := by simpa using decomp
      exact ⟨ds,ms,refs,e ▸ cnt,e ▸ num,wire,mask,e ▸ ok⟩
    | cons g tail ih =>
      have decomp' : C=(pre++[g])++tail := by simpa [List.append_assoc] using decomp
      by_cases R : g.a=i ∨ g.b=i
      · have bit : reader i g = true := by simpa [reader] using R
        obtain ⟨extra,rr,bound,H⟩ := omit_reader g hi ok R
        apply ih (pre++[g]) decomp' ds (extra++ms) rr _ _ wire (masked_more mask extra) H
        · simp [List.countP_append,bit]; omega
        · simp [List.countP_append,bit]; omega
      · have bit : reader i g = false := by simp [reader,show g.a≠i from fun e => R (Or.inl e),show g.b≠i from fun e => R (Or.inr e)]
        obtain ⟨ra,rb⟩ := reg pre g tail decomp (fun e => R (Or.inl e)) (fun e => R (Or.inr e))
        obtain ⟨d,rr,w,m,h⟩ := keep_gate ok g ra rb wire mask
        apply ih (pre++[g]) decomp' (ds++[d]) ms rr _ _ w m h
        · simp [List.countP_append,bit]; omega
        · simpa [List.countP_append,bit] using num
  exact loop [] C (by simp) [] [] _ rfl (by simp) Wired.nil (by intro d hd; cases hd) (base_ok n i hi c)

end KardashevTwoTapRender

namespace KardashevTwoTapRender

theorem before_tail (n : Nat) (pre tail : List Node) (w : Nat) (lt : w<n+pre.length) (x : Row) :
    (nearWs n (pre++tail) x).getD w false=(nearWs n pre x).getD w false ∧
    (farWs n (pre++tail) x).getD w false=(farWs n pre x).getD w false := by
  induction tail generalizing pre with
  | nil => simp
  | cons d rest ih =>
    have finer := ih (pre++[d]) (by simp; omega)
    rw [List.append_assoc,List.singleton_append] at finer
    rwa [nearWs_snoc,farWs_snoc,read_before _ (by rwa [nearWs_len]),read_before _ (by rwa [farWs_len])] at finer

theorem split_index {α : Type} (ds : List α) (k : Nat) (lt : k<ds.length) :
    ∃ pre d post, ds=pre++d::post ∧ pre.length=k := by
  induction ds generalizing k with
  | nil => simp at lt
  | cons a ds ih =>
    cases k with
    | zero => exact ⟨[],a,ds,rfl,rfl⟩
    | succ k =>
      obtain ⟨pre,d,post,eq,len⟩ := ih k (by simp at lt; omega)
      exact ⟨a::pre,d,post,by simp [eq],by simp [len]⟩

def turnMark (w : Nat) (s : Bool) (m : Mark) : Mark :=
  if m.wire=w then ⟨m.wire,Unary.ofFun (fun z => (m.action.act (z != s) != s))⟩ else m

theorem output_mark (w : Nat) (s x : Bool) (m : Option Mark) :
    applySite (m.map (turnMark w s)) w (x != s) = (applySite m w x != s) := by
  cases m with
  | none => rfl
  | some m =>
    by_cases e : m.wire=w <;> cases s <;> cases x <;> simp [turnMark,e,applySite]

theorem known_before {ms w j t} (lt : j<w) (s : Bool) (fit : fits j t) (ok : known ms t) :
    known (ms.map (turnMark w s)) t := by
  cases t with
  | none => trivial
  | some a =>
    have ne : a.wire≠w := by change a.wire=j at fit; omega
    exact List.mem_map.mpr ⟨a,ok,by simp [turnMark,ne]⟩

theorem two_cover (ms : List Mark) (le : ms.length≤2) : ∃ a b : Mark, ∀ e ∈ ms, e=a ∨ e=b := by
  let zero : Mark := ⟨0,identity⟩
  cases ms with
  | nil => exact ⟨zero,zero,by simp⟩
  | cons a tl =>
    cases tl with
    | nil => exact ⟨a,a,by simp⟩
    | cons b tl =>
      have et : tl=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at le; omega)
      subst tl
      exact ⟨a,b,by simp⟩

def flipNode (d : Node) (s : Bool) : Node :=
  {d with g := ⟨code (fun a b => table d.g.op a b != s),d.g.a,d.g.b⟩}

theorem flip_near (d : Node) (s : Bool) (ws : List Bool) : (flipNode d s).g.eval ws=(d.g.eval ws != s) :=
  table_code (fun a b => table d.g.op a b != s) _ _
theorem flip_far (d : Node) (s : Bool) (ws : List Bool) : (flipNode d s).eval ws=(d.eval ws != s) :=
  table_code (fun a b => table d.g.op a b != s) _ _

theorem narrow {n : Nat} {ds : List Node} {ms : List Mark} {w : Nat} (wn : n≤w) (lt : w<n+ds.length)
    (s : Bool) (tag : Option Mark) (useTag : known ms tag) (num : ms.length ≤ 2)
    (wire : Wired n ds) (mask : Masked ms ds) :
    ∃ (D : List Gate) (t1 t2 : Tap), D.length ≤ ds.length ∧ w=n+D.length-1 ∧
      (∀ x, (run D (inp n x)).getD w false = ((nearWs n ds x).getD w false != s)) ∧
      ∀ x, valueTapped [t1,t2] D w (inp n x) = (applySite tag w ((farWs n ds x).getD w false) != s) := by
  obtain ⟨pre,d,post,eq,hp⟩ := split_index ds (w-n) (by omega)
  have pos : w=n+pre.length := by omega
  let nodes := pre++[d]
  have dsEq : ds=nodes++post := by simpa [nodes,List.append_assoc] using eq
  let changed := pre++[flipNode d s]
  have wire0 : Wired n nodes := Wired.prefix (dsEq ▸ wire)
  have before (g : Node) (hg : g ∈ nodes) : g.g.a<w ∧ g.g.b<w := by
    obtain ⟨k,hk,eg⟩ := List.getElem_of_mem hg
    have bd := wire0 k g (by rw [List.getElem?_eq_getElem hk,eg])
    have len : nodes.length=pre.length+1 := by simp [nodes]
    omega
  have mask0 (e : Node) (he : e ∈ nodes) := mask e (dsEq ▸ List.mem_append_left post he)
  let ms' := ms.map (turnMark w s)
  obtain ⟨a,b,cover⟩ := two_cover ms' (by simpa [ms'] using num)
  have cov {k : Option Mark} (h : known ms' k) : covered a b k := by
    intro j ej; subst k; exact cover _ h
  have each (g : Node) (hg : g ∈ nodes) : covered a b g.left ∧ covered a b g.right := by
    obtain ⟨fa,fb,ka,kb⟩ := mask0 g hg
    exact ⟨cov (known_before (before g hg).1 s fa ka),cov (known_before (before g hg).2 s fb kb)⟩
  have cov' : ∀ g ∈ changed, covered a b g.left ∧ covered a b g.right := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact each _ (List.mem_append_left _ h)
    · have e := List.mem_singleton.mp h
      subst g; exact each d (List.mem_append_right _ List.mem_cons_self)
  have lastCov : covered a b (tag.map (turnMark w s)) := by
    apply cov
    cases tag with
    | none => trivial
    | some j => exact List.mem_map.mpr ⟨j,useTag,rfl⟩
  obtain ⟨t1,t2,real⟩ := realize (w:=w) changed lastCov cov'
  have wl : w < n+nodes.length := by simp [nodes];omega
  have eqs (x : Row) := before_tail n nodes post w wl x
  refine ⟨changed.map Node.g,t1,t2,by simp [changed,eq] <;> omega,by simp [changed] <;> omega,?_,?_⟩
  · intro x
    have old := (eqs x).1
    rw [← dsEq] at old
    change (nearWs n changed x).getD w false=_
    rw [old]
    simp only [nodes,changed,nearWs_snoc,pos,← nearWs_len n pre x,read_last,flip_near]
  · intro x
    have old := (eqs x).2
    rw [← dsEq] at old
    rw [real,old]
    change applySite _ w ((farWs n changed x).getD w false)=_
    simp only [nodes,changed,farWs_snoc,pos,← farWs_len n pre x,read_last,flip_far]
    exact output_mark _ _ _ tag

end KardashevTwoTapRender

namespace KardashevTwoTapRender
-- Counting and finite input coding from Excelsior’s Apache-2.0 Sym.step proof.
def cnt (m : Nat) (x : Row) : Nat := ((List.range m).map x).count true

/-- The goal's function on `m` inputs, as a function of an assignment. -/
def F (m r : Nat) : Signal := fun x => sym r ((List.range m).map x)

theorem F_eq (m r : Nat) (x : Row) : F m r x = r.testBit (cnt m x) := rfl

theorem cnt_succ (m : Nat) (x : Row) : cnt (m + 1) x = cnt m x + (x m).toNat := by
  unfold cnt
  rw [List.range_succ, List.map_append, List.count_append]
  cases h : x m <;> simp [h]

theorem cnt_congr {m : Nat} {x y : Row} (h : ∀ j, j < m → x j = y j) : cnt m x = cnt m y := by
  unfold cnt
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem cnt_ins : ∀ (n : Nat) {i : Nat} (c : Bool) (x : Row), i ≤ n →
    cnt (n + 1) (insert i c x) = cnt n x + c.toNat
  | 0, i, c, x, hi => by
    have : i = 0 := by omega
    subst this
    cases c <;> simp [cnt_succ, cnt, insert]
  | n + 1, i, c, x, hi => by
    rw [cnt_succ]
    by_cases h : i ≤ n
    · have h1 : ¬ n + 1 < i := by omega
      have h2 : ¬ n + 1 = i := by omega
      have e : insert i c x (n + 1) = x n := by simp [insert, h1, h2]
      rw [cnt_ins n c x h, cnt_succ, e]; omega
    · have hi' : i = n + 1 := by omega
      subst hi'
      have e1 : cnt (n + 1) (insert (n + 1) c x) = cnt (n + 1) x := cnt_congr (fun j hj => by simp [insert, hj])
      have e2 : insert (n + 1) c x (n + 1) = c := by simp [insert]
      rw [e1, e2]

def upd (x : Row) (i : Nat) (v : Bool) : Row := fun j => if j = i then v else x j

theorem cnt_upd : ∀ (m : Nat) (x : Row) {i : Nat} (v : Bool), i < m →
    cnt m (upd x i v) + (x i).toNat = cnt m x + v.toNat
  | 0, _, _, _, h => by omega
  | m + 1, x, i, v, h => by
    rw [cnt_succ, cnt_succ]
    by_cases h' : i < m
    · have ih := cnt_upd m x v h'
      have hne : ¬ m = i := by omega
      have e : upd x i v m = x m := by simp [upd, hne]
      rw [e]; omega
    · have hi : i = m := by omega
      subst hi
      have e1 : cnt i (upd x i v) = cnt i x := cnt_congr (fun j hj => by
        have hne : ¬ j = i := by omega
        simp [upd, hne])
      have e2 : upd x i v i = v := by simp [upd]
      rw [e1, e2]; omega

def zero : Row := fun _ => false

theorem cnt_zero (m : Nat) : cnt m zero = 0 := by
  unfold cnt
  rw [List.count_eq_zero]
  simp [zero]

def headOnes (k : Nat) : Row := fun i => decide (i < k)

theorem cnt_headOnes (m k : Nat) : cnt m (headOnes k) = min m k := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, ih]
    by_cases h : m < k
    · simp [headOnes, h, Nat.min_eq_left (by omega : m ≤ k), Nat.min_eq_left (by omega : m + 1 ≤ k)]
    · simp [headOnes, h, Nat.min_eq_right (by omega : k ≤ m), Nat.min_eq_right (by omega : k ≤ m + 1)]

theorem exists_code : ∀ (m : Nat) (x : Row), ∃ k, k < 2 ^ m ∧ ∀ i, i < m → k.testBit i = x i
  | 0, _ => ⟨0, by simp, by intro i hi; omega⟩
  | m + 1, x => by
    obtain ⟨k, hk, hb⟩ := exists_code m x
    refine ⟨2 ^ m * (x m).toNat + k, ?_, ?_⟩
    · have h1 : (x m).toNat ≤ 1 := by cases x m <;> simp
      have h2 := Nat.mul_le_mul_left (2 ^ m) h1
      rw [Nat.pow_succ]
      omega
    · intro i hi
      rw [Nat.testBit_two_pow_mul_add _ hk]
      by_cases h : i < m
      · simp [h, hb i h]
      · have e : i = m := by omega
        subst e
        cases x i <;> simp

theorem face_correct {n i v : Nat} (hi : i≤n) (c : Bool) (C : List Gate) (o : Nat)
    (H : Computes (n+1) C o (sym v)) (x : Row) :
    source n i c C o x = F n (if c then v/2 else v%2^(n+1)) x := by
  obtain ⟨k,hk,eq⟩ := exists_code (n+1) (insert i c x)
  have same : bits (n+1) k = inp (n+1) (insert i c x) := by
    apply List.map_congr_left
    intro j hj;exact eq j (List.mem_range.mp hj)
  have hc := H k hk
  rw [same] at hc
  change source n i c C o x = F (n+1) v (insert i c x) at hc
  rw [hc,F_eq,F_eq,cnt_ins n c x hi]
  have bound : cnt n x≤n := by simpa [cnt] using (List.count_le_length (a:=true) (l:=(List.range n).map x))
  cases c
  · simp [Nat.testBit_mod_two_pow,show cnt n x<n+1 by omega]
  · simp [Nat.testBit_div_two]

theorem nonconstant {n v : Nat} (h : ∃ k,k<n ∧ v.testBit k≠v.testBit (k+1)) :
    ¬ ∃ b, ∀ x, F n v x=b := by
  rintro ⟨b,hb⟩
  obtain ⟨k,hk,diff⟩ := h
  have a:=hb (headOnes k);have b':=hb (headOnes (k+1))
  simp only [F_eq,cnt_headOnes,Nat.min_eq_right (by omega : k≤n)] at a
  simp only [F_eq,cnt_headOnes,Nat.min_eq_right (by omega : k+1≤n)] at b'
  exact diff (a.trans b'.symm)

theorem nonliteral {n v j : Nat} (hn : 2≤n) (hj : j<n) (phase : Bool) :
    ¬ ∀ x, F n v x=(x j != phase) := by
  intro h
  obtain ⟨l,hl,neq⟩ : ∃ l, l<n ∧ l≠j := by
    by_cases z : j=0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,by omega⟩
  have c1 : ∀ k, k<n → cnt n (upd zero k true)=1 := by
    intro k hk
    have hh:=cnt_upd n zero true hk
    simp [cnt_zero,zero] at hh;exact hh
  have h1:=h (upd zero j true);have h2:=h (upd zero l true)
  rw [F_eq,c1 j hj] at h1
  rw [F_eq,c1 l hl] at h2
  cases phase <;> simp_all [upd,zero,Ne.symm neq]

theorem primary_near {n : Nat} (ds : List Node) {j} (hj : j<n) (x : Row) :
    (nearWs n ds x).getD j false=x j := by
  have h := (before_tail n [] ds j (by simpa using hj) x).1
  change (nearWs n ([]++ds) x).getD j false=(inp n x).getD j false at h
  rw [List.nil_append,inpD] at h
  simpa [hj] using h

end KardashevTwoTapRender

open KardashevTwoTapRender in
theorem Tap.splice_two_readers : Tap.splice_two_readers.Statement := by
  intro n L v i c C out hn hL hi size output comp low readers first reg delta
  let near := if c then v/2 else v%2^(n+1)
  let far := if c then v%2^(n+1) else v/2
  have regular : regularFrom n i c C := by
    intro pre g post e ha hb
    exact ⟨reg pre g post e ha hb g.a (Or.inl rfl),reg pre g post e ha hb g.b (Or.inr rfl)⟩
  obtain ⟨ds,ms,refs,length,num,wired,masked,consistent⟩ := compileAll hi c C regular
  change C.countP (reader i)=2 at readers
  have dl : ds.length=L := by omega
  have on (x : Row) : source n i c C out x = F n near x := face_correct hi c C out comp x
  have off (x : Row) : source n i (!c) C out x = F n far x := by
    have H := face_correct hi (!c) C out comp x
    cases c <;> exact H
  have H := consistent out
  cases ref : refs out with
  | bad e =>
    rw [ref] at H
    exact (nonconstant delta ⟨e,fun x => (on x).symm.trans (H x)⟩).elim
  | wire j s m =>
    rw [ref] at H
    obtain ⟨lt,fit,hk,na,fa⟩ := H
    have lower : n≤j := by
      by_cases hj : j<n
      · exact (nonliteral (v:=near) hn hj s (fun x => by rw [← on x,na x,primary_near ds hj x])).elim
      · omega
    obtain ⟨D,t1,t2,le,outputD,normal,tapped⟩ := narrow lower lt s m hk (by omega) wired masked
    have computes : Computes n D j (sym near) := by
      intro k _
      let x : Row := fun j => k.testBit j
      exact (normal x).trans ((na x).symm.trans (on x))
    have exactLen : D.length=L := by
      apply Classical.byContradiction;intro neq
      exact low ⟨D,j,by omega,computes⟩
    have jL : j=n+L-1 := by simpa only [exactLen] using outputD
    refine ⟨D,exactLen,jL ▸ computes,t1,t2,?_⟩
    intro k _
    let x : Row := fun j => k.testBit j
    rw [←outputD]
    exact (tapped x).trans ((fa x).symm.trans (off x))

open Mod3

theorem Tap.tap_reduction_by_two_readers :
    Tap.tight_two_readers.Statement → Tap.splice_two_readers.Statement → Tap.tap_reduction.Statement := by
  intro tight splice n L v c C out hn hL a b d len comp low
  obtain ⟨size,output,i,hi,pair,first,regular⟩ := tight n L v c C out hn hL a b d len comp low
  apply splice n L v i c C out hn hL hi size output comp low pair first regular
  have change : ∀ w : Nat, w%2^n ≠ w/2%2^n → ∃ k, k<n ∧ w.testBit k ≠ w.testBit (k+1) := by
    intro w ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two]
    by_cases hk : k<n
    · have eq : w.testBit k = w.testBit (k+1) := by
        apply Classical.byContradiction; intro neq; exact no ⟨k,hk,neq⟩
      simp [hk,eq,Nat.add_comm]
    · simp [hk]
  cases c
  · obtain ⟨k,hk,ne⟩ := change v a
    refine ⟨k,hk,?_⟩
    simpa [Nat.testBit_mod_two_pow,show k<n+1 by omega,show k+1<n+1 by omega] using ne
  · apply change (v/2)
    simpa [Nat.div_div_eq_div_mul] using b
theorem Tap.tap_reduction : Tap.tap_reduction.Statement := Tap.tap_reduction_by_two_readers Tap.tight_two_readers Tap.splice_two_readers
#print axioms Tap.tap_reduction

private theorem modNine {n : Nat} (hn : n≤5) (x : Nat) : sym 9 (bits n x)=mod3 0 (bits n x) := by
  let k:=(bits n x).count true
  have e : k≤n := by simpa [k,bits] using List.count_le_length (a:=true) (l:=bits n x)
  change (9 : Nat).testBit k = (k%3==0)
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with h|h|h|h|h|h <;> rw [h] <;> decide

theorem Mod3.five_zero_splice : Mod3.five_zero_splice.Statement := by
  rintro low ⟨C,o,sz,comp⟩
  have here : Computes 5 C o (sym 9) := fun x hx => (comp x hx).trans (modNine (by decide) x).symm
  have no : ¬HasSize 4 (sym 9) 6 := by
    rintro ⟨D,k,sz,h⟩
    exact low ⟨D,k,sz,fun x hx => (h x hx).trans (modNine (by decide) x)⟩
  exact Tap.tap_reduction 4 7 9 false C o (by decide) (by decide) (by decide) (by decide) (by decide) sz here no
