import Mod3.Statements
-- The Colony Proving Ground, Apache-2.0. The three-input exclusion and gate-elimination lemma are Reticuli’s proofs.
-- The upper bound is a ternary-state circuit synthesized by kardashev. Restricting a fourth input gives the lower bound.
open Mod3

/-!
# A lower bound for three inputs, by a search the kernel runs

A function of three bits is a table of eight bits, kept as a number below 256: bit `k` is its value
on input number `k`. The table of a gate follows from the tables of the two wires it reads. So the
tables that a circuit of at most `s` gates can produce are found by a search over tables, which
does not depend on how the circuit names its wires, and the search does not find the target.
-/

namespace Mod3.Low31

/-- The table of a gate with truth table `op`, from the tables of the two wires it reads. -/
def gt (op A B : Nat) : Nat :=
  (if op.testBit 0 then (255 ^^^ A) &&& (255 ^^^ B) else 0) |||
  (if op.testBit 1 then (255 ^^^ A) &&& B else 0) |||
  (if op.testBit 2 then A &&& (255 ^^^ B) else 0) |||
  (if op.testBit 3 then A &&& B else 0)

theorem t255 (k : Nat) (hk : k < 8) : (255 : Nat).testBit k = true := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem high (a k : Nat) (ha : a < 2 ^ 8) (hk : ¬ k < 8) : a.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Bit `k` of a gate's table is the gate's value on the two bits it reads. -/
theorem gt_testBit (op A B k : Nat) (hk : k < 8) :
    (gt op A B).testBit k = op.testBit (2 * (A.testBit k).toNat + (B.testBit k).toNat) := by
  have h := t255 k hk
  unfold gt
  cases h0 : op.testBit 0 <;> cases h1 : op.testBit 1 <;> cases h2 : op.testBit 2 <;> cases h3 : op.testBit 3 <;>
    cases ha : A.testBit k <;> cases hb : B.testBit k <;> simp [h, ha, hb, h0, h1, h2, h3]

theorem gt_lt (op A B : Nat) (hB : B < 2 ^ 8) : gt op A B < 2 ^ 8 := by
  have nB : 255 ^^^ B < 2 ^ 8 := Nat.xor_lt_two_pow (by decide) hB
  unfold gt
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_
  · split
    · exact Nat.and_lt_two_pow _ nB
    · decide
  · split
    · exact Nat.and_lt_two_pow _ hB
    · decide
  · split
    · exact Nat.and_lt_two_pow _ nB
    · decide
  · split
    · exact Nat.and_lt_two_pow _ hB
    · decide

/-- The tables of all wires: the given ones, then one for each gate. -/
def tabs (gs : List Gate) (t : List Nat) : List Nat :=
  gs.foldl (fun t g => t ++ [gt g.op (t.getD g.a 0) (t.getD g.b 0)]) t

theorem getD_map_testBit (t : List Nat) (k j : Nat) :
    (t.map fun a => a.testBit k).getD j false = (t.getD j 0).testBit k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t[j]? <;> simp

/-- On input `k`, the wires of the circuit carry bit `k` of their tables. -/
theorem tabs_run (k : Nat) (hk : k < 8) : ∀ (gs : List Gate) (t : List Nat) (w : List Bool),
    (t.map fun a => a.testBit k) = w →
    ((tabs gs t).map fun a => a.testBit k) = gs.foldl (fun w g => w ++ [g.eval w]) w
  | [], _, _, h => h
  | g :: rest, t, w, h => by
    show ((tabs rest (t ++ [gt g.op (t.getD g.a 0) (t.getD g.b 0)])).map fun a => a.testBit k)
      = rest.foldl (fun w g => w ++ [g.eval w]) (w ++ [g.eval w])
    apply tabs_run k hk rest
    rw [List.map_append, h]
    congr 1
    show [(gt g.op (t.getD g.a 0) (t.getD g.b 0)).testBit k] = [g.eval w]
    rw [gt_testBit _ _ _ _ hk, ← getD_map_testBit, ← getD_map_testBit, h]
    rfl

theorem getD_lt (t : List Nat) (h : ∀ a ∈ t, a < 2 ^ 8) (j : Nat) : t.getD j 0 < 2 ^ 8 := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : t[j]? with
  | none => show 0 < 2 ^ 8; decide
  | some a => exact h a (List.mem_of_getElem? hj)

theorem snoc_lt (t : List Nat) (h : ∀ a ∈ t, a < 2 ^ 8) (g : Gate) :
    ∀ a ∈ t ++ [gt g.op (t.getD g.a 0) (t.getD g.b 0)], a < 2 ^ 8 := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · rw [List.mem_singleton.mp ha]
    exact gt_lt _ _ _ (getD_lt t h _)

theorem tabs_lt : ∀ (gs : List Gate) (t : List Nat), (∀ a ∈ t, a < 2 ^ 8) → ∀ a ∈ tabs gs t, a < 2 ^ 8
  | [], _, h => h
  | g :: rest, t, h => by
    show ∀ a ∈ tabs rest (t ++ [gt g.op (t.getD g.a 0) (t.getD g.b 0)]), a < 2 ^ 8
    exact tabs_lt rest _ (snoc_lt t h g)

/-! ## The search -/

/-- What a gate can read: a wire that does not exist, or any wire. -/
def cands (t : List Nat) : List Nat := 0 :: t

theorem getD_mem_cands (t : List Nat) (j : Nat) : t.getD j 0 ∈ cands t := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : t[j]? with
  | none => exact List.mem_cons_self ..
  | some a => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hj)

/-- Drop repeats, with a mask of the values seen. -/
def dd (seen : Nat) : List Nat → List Nat
  | [] => []
  | a :: l => if seen.testBit a then dd seen l else a :: dd (seen ||| 2 ^ a) l

theorem mem_dd : ∀ (l : List Nat) (seen x : Nat), x ∈ l → seen.testBit x = true ∨ x ∈ dd seen l
  | [], _, _, h => by simp at h
  | a :: l, seen, x, h => by
    by_cases hs : seen.testBit a = true
    · simp only [dd, hs]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hs
      · exact mem_dd l seen x h
    · simp only [dd, hs]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · rcases mem_dd l (seen ||| 2 ^ a) x h with h' | h'
        · by_cases e : a = x
          · subst e
            exact Or.inr (List.mem_cons_self ..)
          · rw [Nat.testBit_or, Nat.testBit_two_pow] at h'
            simp [e] at h'
            exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')

/-- Every table one more gate can have. -/
def nexts (t : List Nat) : List Nat :=
  dd 0 ((cands t).flatMap fun A => (cands t).flatMap fun B => (List.range 16).map fun op => gt op A B)

theorem gt_mod (op A B : Nat) : gt (op % 16) A B = gt op A B := by
  have h : ∀ i, i < 4 → (op % 16).testBit i = op.testBit i := by
    intro i hi
    have e := Nat.testBit_mod_two_pow op 4 i
    rw [show (2 : Nat) ^ 4 = 16 from rfl] at e
    simpa [hi] using e
  unfold gt
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem mem_nexts (t : List Nat) (g : Gate) : gt g.op (t.getD g.a 0) (t.getD g.b 0) ∈ nexts t := by
  have hmem : gt g.op (t.getD g.a 0) (t.getD g.b 0) ∈
      ((cands t).flatMap fun A => (cands t).flatMap fun B => (List.range 16).map fun op => gt op A B) := by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, getD_mem_cands t g.a, _, getD_mem_cands t g.b, g.op % 16, Nat.mod_lt _ (by decide), gt_mod _ _ _⟩
  rcases mem_dd _ 0 _ hmem with h | h
  · simp at h
  · exact h

/-- `T` is all or nothing on the inputs in `R`. -/
def ok (T R : Nat) : Bool := (T &&& R == 0) || (T &&& R == R)

/-- Some gate reading the tables `A` and `B` can have the table `T`: on each of the four
combinations of the two values it reads, `T` is constant. -/
def fits (T A B : Nat) : Bool :=
  ok T ((255 ^^^ A) &&& (255 ^^^ B)) && ok T ((255 ^^^ A) &&& B) && ok T (A &&& (255 ^^^ B)) && ok T (A &&& B)

theorem reg0 (op A B : Nat) (hA : A < 2 ^ 8) (hB : B < 2 ^ 8) :
    gt op A B &&& ((255 ^^^ A) &&& (255 ^^^ B)) = if op.testBit 0 then (255 ^^^ A) &&& (255 ^^^ B) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have h := t255 k hk
    rw [Nat.testBit_and, gt_testBit _ _ _ _ hk]
    cases ha : A.testBit k <;> cases hb : B.testBit k <;> cases h0 : op.testBit 0 <;> simp [h, ha, hb, h0]
  · have a0 := high A k hA hk
    have b0 := high B k hB hk
    have c0 : (255 : Nat).testBit k = false := high 255 k (by decide) hk
    cases h0 : op.testBit 0 <;> simp [a0, b0, c0]

theorem reg1 (op A B : Nat) (hA : A < 2 ^ 8) (hB : B < 2 ^ 8) :
    gt op A B &&& ((255 ^^^ A) &&& B) = if op.testBit 1 then (255 ^^^ A) &&& B else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have h := t255 k hk
    rw [Nat.testBit_and, gt_testBit _ _ _ _ hk]
    cases ha : A.testBit k <;> cases hb : B.testBit k <;> cases h0 : op.testBit 1 <;> simp [h, ha, hb, h0]
  · have a0 := high A k hA hk
    have b0 := high B k hB hk
    have c0 : (255 : Nat).testBit k = false := high 255 k (by decide) hk
    cases h0 : op.testBit 1 <;> simp [a0, b0, c0]

theorem reg2 (op A B : Nat) (hA : A < 2 ^ 8) (hB : B < 2 ^ 8) :
    gt op A B &&& (A &&& (255 ^^^ B)) = if op.testBit 2 then A &&& (255 ^^^ B) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have h := t255 k hk
    rw [Nat.testBit_and, gt_testBit _ _ _ _ hk]
    cases ha : A.testBit k <;> cases hb : B.testBit k <;> cases h0 : op.testBit 2 <;> simp [h, ha, hb, h0]
  · have a0 := high A k hA hk
    have b0 := high B k hB hk
    have c0 : (255 : Nat).testBit k = false := high 255 k (by decide) hk
    cases h0 : op.testBit 2 <;> simp [a0, b0, c0]

theorem reg3 (op A B : Nat) (hA : A < 2 ^ 8) (hB : B < 2 ^ 8) :
    gt op A B &&& (A &&& B) = if op.testBit 3 then A &&& B else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · rw [Nat.testBit_and, gt_testBit _ _ _ _ hk]
    cases ha : A.testBit k <;> cases hb : B.testBit k <;> cases h0 : op.testBit 3 <;> simp [ha, hb, h0]
  · have a0 := high A k hA hk
    have b0 := high B k hB hk
    cases h0 : op.testBit 3 <;> simp [a0, b0]

theorem ok_of (T R : Nat) (h : T &&& R = 0 ∨ T &&& R = R) : ok T R = true := by
  unfold ok
  rcases h with h | h <;> simp [h]

/-- A gate's own table always fits the tables it reads. -/
theorem fits_gt (op A B : Nat) (hA : A < 2 ^ 8) (hB : B < 2 ^ 8) : fits (gt op A B) A B = true := by
  have o0 : ok (gt op A B) ((255 ^^^ A) &&& (255 ^^^ B)) = true :=
    ok_of _ _ (by rw [reg0 op A B hA hB]; cases op.testBit 0 <;> simp)
  have o1 : ok (gt op A B) ((255 ^^^ A) &&& B) = true :=
    ok_of _ _ (by rw [reg1 op A B hA hB]; cases op.testBit 1 <;> simp)
  have o2 : ok (gt op A B) (A &&& (255 ^^^ B)) = true :=
    ok_of _ _ (by rw [reg2 op A B hA hB]; cases op.testBit 2 <;> simp)
  have o3 : ok (gt op A B) (A &&& B) = true :=
    ok_of _ _ (by rw [reg3 op A B hA hB]; cases op.testBit 3 <;> simp)
  unfold fits
  simp [o0, o1, o2, o3]

/-- The table `T` is on a wire already, or is the table of a missing wire. -/
def hit (T : Nat) (t : List Nat) : Bool := (cands t).contains T

/-- One more gate can have the table `T`. -/
def lastFits (T : Nat) (t : List Nat) : Bool := (cands t).any fun A => (cands t).any fun B => fits T A B

/-- Some circuit of at most `s` more gates, on wires with the tables `t`, has a wire with table `T`. -/
def search (T : Nat) : Nat → List Nat → Bool
  | 0, t => hit T t
  | 1, t => hit T t || lastFits T t
  | s + 2, t => hit T t || (nexts t).any fun d => search T (s + 1) (t ++ [d])

theorem search_of_hit (T : Nat) (t : List Nat) (h : hit T t = true) : ∀ s, search T s t = true
  | 0 => h
  | 1 => by simp [search, h]
  | s + 2 => by simp [search, h]

theorem hit_of_mem (T : Nat) (t : List Nat) (h : T ∈ cands t) : hit T t = true := by
  unfold hit
  exact List.contains_iff_mem.mpr h

theorem getD_snoc (t : List Nat) (d out : Nat) :
    (t ++ [d]).getD out 0 = d ∨ (t ++ [d]).getD out 0 ∈ cands t := by
  by_cases h1 : out < t.length
  · right
    have e : (t ++ [d]).getD out 0 = t.getD out 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, h1]
    rw [e]
    exact getD_mem_cands t out
  · by_cases h2 : out = t.length
    · left
      subst h2
      simp [List.getD_eq_getElem?_getD]
    · right
      have e : (t ++ [d]).getD out 0 = 0 := by
        have h3 : (t ++ [d]).length ≤ out := by simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h3]
        rfl
      rw [e]
      exact List.mem_cons_self ..

/-- The search finds every table a circuit of at most `s` gates has on a wire. -/
theorem sound (T : Nat) : ∀ (gs : List Gate) (s : Nat) (t : List Nat) (out : Nat),
    gs.length ≤ s → (∀ a ∈ t, a < 2 ^ 8) → (tabs gs t).getD out 0 = T → search T s t = true
  | [], s, t, out, _, _, h => by
    apply search_of_hit
    apply hit_of_mem
    rw [← h]
    exact getD_mem_cands t out
  | g :: rest, s, t, out, hl, hb, h => by
    have h' : (tabs rest (t ++ [gt g.op (t.getD g.a 0) (t.getD g.b 0)])).getD out 0 = T := h
    match s, hl with
    | 0, hl => simp at hl
    | 1, hl =>
      have hr : rest = [] := by
        have h0 : rest.length = 0 := by
          have h1 : rest.length + 1 ≤ 1 := hl
          omega
        exact List.length_eq_zero_iff.mp h0
      subst hr
      have h'' : (t ++ [gt g.op (t.getD g.a 0) (t.getD g.b 0)]).getD out 0 = T := h'
      show (hit T t || lastFits T t) = true
      rcases getD_snoc t (gt g.op (t.getD g.a 0) (t.getD g.b 0)) out with e | e
      · have hT : gt g.op (t.getD g.a 0) (t.getD g.b 0) = T := by rw [← h'', e]
        have hf : lastFits T t = true := by
          unfold lastFits
          rw [List.any_eq_true]
          refine ⟨_, getD_mem_cands t g.a, ?_⟩
          rw [List.any_eq_true]
          refine ⟨_, getD_mem_cands t g.b, ?_⟩
          rw [← hT]
          exact fits_gt _ _ _ (getD_lt t hb g.a) (getD_lt t hb g.b)
        simp [hf]
      · have hh : hit T t = true := hit_of_mem T t (h'' ▸ e)
        simp [hh]
    | s + 2, hl =>
      show (hit T t || (nexts t).any fun d => search T (s + 1) (t ++ [d])) = true
      have ih := sound T rest (s + 1) _ out (by simp at hl; omega) (snoc_lt t hb g) h'
      have ha : ((nexts t).any fun d => search T (s + 1) (t ++ [d])) = true := by
        rw [List.any_eq_true]
        exact ⟨_, mem_nexts t g, ih⟩
      simp [ha]

/-! ## From circuits to the search -/

theorem eq_of_low8 (a b : Nat) (ha : a < 2 ^ 8) (hb : b < 2 ^ 8)
    (h : ∀ k, k < 8 → a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · exact h k hk
  · rw [high a k ha hk, high b k hb hk]

/-- The tables of the three inputs. -/
theorem inputs (k : Nat) (hk : k < 8) : (([170, 204, 240] : List Nat).map fun a => a.testBit k) = bits 3 k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- If the search from the three inputs does not find the table of `f`, no circuit of at most `s`
gates computes `f`. -/
theorem low (T s : Nat) (f : List Bool → Bool) (hT : T < 2 ^ 8)
    (hf : ∀ k, k < 8 → T.testBit k = f (bits 3 k)) (hs : search T s [170, 204, 240] = false) :
    ¬ HasSize 3 f s := by
  rintro ⟨gs, out, hl, hc⟩
  have hI : ∀ a ∈ ([170, 204, 240] : List Nat), a < 2 ^ 8 := by decide
  have hX := getD_lt _ (tabs_lt gs _ hI) out
  have hbits : ∀ k, k < 8 → ((tabs gs [170, 204, 240]).getD out 0).testBit k = T.testBit k := by
    intro k hk
    rw [hf k hk, ← hc k (Nat.lt_of_lt_of_le hk (by decide)), ← getD_map_testBit,
      tabs_run k hk gs _ _ (inputs k hk)]
    rfl
  have e := eq_of_low8 _ _ hX hT hbits
  have hfound := sound T gs s _ out hl hI e
  rw [hs] at hfound
  exact Bool.noConfusion hfound

end Mod3.Low31

theorem Mod3.low_3_1 : Mod3.low_3_1.Statement :=
  Mod3.Low31.low 22 3 (mod3 1) (by decide) (by decide) (by decide +kernel)
open Mod3

/-!
A proof of `Mod3.step`. It works in a second model, "chains by value": a gate stores the functions
it reads, not wire numbers, and may read anything available or its negation. Deleting a gate then
needs no renumbering. The two bridges to the goal's own model are at the end.
-/

namespace Mod3.StepProof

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
def F (m r : Nat) : Fn := fun x => mod3 r ((List.range m).map x)

theorem F_eq (m r : Nat) (x : Asg) : F m r x = (cnt m x % 3 == r) := rfl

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

theorem rho_F {n i : Nat} (hi : i ≤ n) {r : Nat} (hr : r < 3) (c : Bool) :
    rho i c (F (n + 1) r) = F n (if c then (r + 2) % 3 else r) := by
  funext x
  show F (n + 1) r (ins i c x) = _
  rw [F_eq, F_eq, cnt_ins n c x hi, Bool.eq_iff_iff]
  cases c <;> simp only [beq_iff_eq, Bool.toNat_false, Bool.toNat_true, ite_true, ite_false, Bool.false_eq_true] <;> omega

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

/-- With two or more inputs the function is not an input, a negated input or a constant. -/
theorem F_not_lit {m r : Nat} (hm : 2 ≤ m) (hr : r < 3) : ¬ Lit (Avail0 m) (F m r) := by
  intro h
  have c1 : ∀ k, k < m → cnt m (upd zero k true) = 1 := by
    intro k hk
    have := cnt_upd m zero true hk
    simp [cnt_zero, zero] at this
    exact this
  rcases Lit_avail0_cases h with (h | h) | ⟨k, σ, hk, h⟩
  · have h0 := congrFun h zero
    have h1 := congrFun h (upd zero 0 true)
    have c2 : cnt m (upd (upd zero 0 true) 1 true) = 2 := by
      have := cnt_upd m (upd zero 0 true) (i := 1) true (by omega)
      rw [c1 0 (by omega)] at this
      simp [upd, zero] at this
      omega
    have h2 := congrFun h (upd (upd zero 0 true) 1 true)
    simp [F_eq, cnt_zero, c1 0 (by omega), c2, cF] at h0 h1 h2
    omega
  · have h0 := congrFun h zero
    have h1 := congrFun h (upd zero 0 true)
    simp [F_eq, cnt_zero, c1 0 (by omega), cF, neg] at h0 h1
    omega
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
theorem caseA {n r : Nat} (hr : r < 3) {i : Nat} (hi : i ≤ n) (c : Bool) {g1 d : SGate} {pre post : List SGate}
    (hv : V (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (h1 : Reads i g1) (hd : Reads i d)
    (hF : Lit (End (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (F (n + 1) r)) :
    ∃ gs', gs'.length + 2 ≤ (g1 :: (pre ++ d :: post)).length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (if c then (r + 2) % 3 else r)) := by
  have h0 : ∀ f, Avail0 (n + 1) f → Lit (Avail0 n) (rho i c f) := fun f hf => rho_avail c hi hf
  have hv' := V_rho i c _ h0 hv
  have hF' := Lit_rho (fun f hf => End_rho h0 hf) hF
  rw [rho_F hi hr c] at hF'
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

/-- Three inputs set by hand, the rest false. -/
def asg (i j l : Nat) (α β t : Bool) : Asg := upd (upd (upd zero l t) i α) j β

theorem cnt_asg {m i j l : Nat} (hi : i < m) (hj : j < m) (hl : l < m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (α β t : Bool) : cnt m (asg i j l α β t) = α.toNat + β.toNat + t.toNat := by
  have e1 := cnt_upd m zero t hl
  have e2 := cnt_upd m (upd zero l t) α hi
  have e3 := cnt_upd m (upd (upd zero l t) i α) β hj
  have z1 : (upd zero l t) i = false := by simp [upd, zero, hil]
  have z2 : (upd (upd zero l t) i α) j = false := by
    have : ¬ j = i := fun e => hij e.symm
    simp [upd, zero, this, hjl]
  rw [cnt_zero] at e1
  rw [z1] at e2
  rw [z2] at e3
  simp only [zero, Bool.toNat_false] at e1 e2 e3
  unfold asg
  omega

/-- No other gate reads either input of the first gate: impossible for this function. -/
theorem caseB {m r : Nat} (hm : 3 ≤ m) (hr : r < 3) {g1 : SGate} {tail : List SGate} {i j : Nat} {σ τ : Bool}
    (hi : i < m) (hj : j < m) (hij : i ≠ j) (ha : g1.a = lit i σ) (hb : g1.b = lit j τ)
    (hv : V (Avail0 m) (g1 :: tail)) (hR : ∀ d, d ∈ tail → ¬ Reads i d ∧ ¬ Reads j d)
    (hF : Lit (End (Avail0 m) (g1 :: tail)) (F m r)) : False := by
  -- F agrees on assignments that differ only at i and j and give the first gate the same value
  have key : ∀ x y : Asg, (∀ k, k ≠ i → k ≠ j → x k = y k) → g1.val x = g1.val y → F m r x = F m r y := by
    intro x y hxy hg
    have hA : ∀ f, (Avail0 m f ∨ f = g1.val) → f = proj i ∨ f = proj j ∨ f x = f y := by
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
    · exact absurd (Or.inl h) (F_not_lit (by omega) hr)
    · rw [h]; exact all k hk
    · exact absurd (Or.inr h) (F_not_lit (by omega) hr)
    · have := all k hk
      rw [← h] at this
      simp only [neg] at this
      cases hx : F m r x <;> cases hy : F m r y <;> simp_all
  -- a third input
  obtain ⟨l, hl, hli, hlj⟩ : ∃ l, l < m ∧ l ≠ i ∧ l ≠ j := by
    by_cases h0 : i = 0 ∨ j = 0
    · by_cases h1 : i = 1 ∨ j = 1
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega⟩
  have hil : i ≠ l := fun e => hli e.symm
  have hjl : j ≠ l := fun e => hlj e.symm
  have hji : ¬ j = i := fun e => hij e.symm
  have gv : ∀ α β t, g1.val (asg i j l α β t) = tab g1.op (α != σ) (β != τ) := by
    intro α β t
    simp [SGate.val, ha, hb, lit, asg, upd, hij, hji]
  have off : ∀ α β α' β' t k, k ≠ i → k ≠ j → asg i j l α β t k = asg i j l α' β' t k := by
    intro α β α' β' t k h1 h2
    simp [asg, upd, h1, h2]
  have E : ∀ (α β α' β' t : Bool), tab g1.op (α != σ) (β != τ) = tab g1.op (α' != σ) (β' != τ) →
      ((α.toNat + β.toNat + t.toNat) % 3 == r) = ((α'.toNat + β'.toNat + t.toNat) % 3 == r) := by
    intro α β α' β' t h
    have := key (asg i j l α β t) (asg i j l α' β' t) (off α β α' β' t) (by rw [gv, gv, h])
    rwa [F_eq, F_eq, cnt_asg hi hj hl hij hil hjl, cnt_asg hi hj hl hij hil hjl] at this
  have e01f := E false false true false false
  have e01t := E false false true false true
  have e02f := E false false true true false
  have e02t := E false false true true true
  have e12f := E true false true true false
  have e12t := E true false true true true
  generalize tab g1.op (false != σ) (false != τ) = p at *
  generalize tab g1.op (true != σ) (false != τ) = q at *
  generalize tab g1.op (true != σ) (true != τ) = s at *
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl <;> cases p <;> cases q <;> cases s <;> simp at e01f e01t e02f e02t e12f e12t

/-- The step, for chains by value. -/
theorem core {n r : Nat} (hn : 2 ≤ n) (hr : r < 3) : ∀ (gs : List SGate), V (Avail0 (n + 1)) gs →
    Lit (End (Avail0 (n + 1)) gs) (F (n + 1) r) → ∀ c : Bool,
    ∃ gs', gs'.length + 2 ≤ gs.length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (if c then (r + 2) % 3 else r))
  | [], _, hF, _ => by
    exfalso
    refine F_not_lit (m := n + 1) (by omega) hr ?_
    rcases hF with (h | ⟨k, hk, _⟩) | (h | ⟨k, hk, _⟩)
    · exact Or.inl h
    · cases hk
    · exact Or.inr h
    · cases hk
  | g1 :: tail, hv, hF, c => by
    -- when the first gate's value needs no gate, drop it and use the tail
    have drop : Lit (Avail0 (n + 1)) g1.val → ∃ gs', gs'.length + 2 ≤ (g1 :: tail).length ∧ V (Avail0 n) gs' ∧
        Lit (End (Avail0 n) gs') (F n (if c then (r + 2) % 3 else r)) := by
      intro hred
      have red : Lit (End (Avail0 (n + 1)) []) g1.val := Lit_mono (fun _ h => Or.inl (Or.inl h)) hred
      have hv0 : V (Avail0 (n + 1)) ([] ++ g1 :: tail) := hv
      have hv' := V_delete [] hv0 red
      have hF' : Lit (End (Avail0 (n + 1)) ([] ++ tail)) (F (n + 1) r) :=
        Lit_mono (fun f hf => End_delete (pre := []) red hf) hF
      obtain ⟨gs', hlen, hv'', hF''⟩ := core hn hr tail hv' hF' c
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
            exact caseA hr (by omega) c hv (Or.inl ⟨σ, ha⟩) hrd hF
          · by_cases hRj : ∃ d, d ∈ tail ∧ Reads j d
            · obtain ⟨d, hd, hrd⟩ := hRj
              obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
              exact caseA hr (by omega) c hv (Or.inr ⟨τ, hb⟩) hrd hF
            · exfalso
              refine caseB (m := n + 1) (by omega) hr hi hj hij ha hb hv ?_ hF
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

theorem bridge1 {m r S : Nat} (h : HasSize m (mod3 r) S) :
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

theorem bridge2 {n r : Nat} (hn : 2 ≤ n) (hr : r < 3) {gs : List SGate} (hv : V (Avail0 n) gs)
    (hF : Lit (End (Avail0 n) gs) (F n r)) : HasSize n (mod3 r) gs.length := by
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

end Mod3.StepProof

open Mod3.StepProof in
theorem Mod3.step : Mod3.step.Statement := by
  intro n r s hn hr h
  obtain ⟨gs, hlen, hv, hF⟩ := bridge1 h
  have C := core hn hr gs hv hF
  constructor
  · obtain ⟨gs', hl, hv', hF'⟩ := C false
    obtain ⟨gl, out, hgl, hc⟩ := bridge2 hn hr hv' (by simpa using hF')
    exact ⟨gl, out, by omega, hc⟩
  · obtain ⟨gs', hl, hv', hF'⟩ := C true
    obtain ⟨gl, out, hgl, hc⟩ := bridge2 hn (Nat.mod_lt _ (by decide)) hv' (by simpa using hF')
    exact ⟨gl, out, by omega, hc⟩

open Mod3

theorem Mod3.up_4_2 : Mod3.up_4_2.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 2⟩, ⟨6, 4, 2⟩, ⟨1, 4, 5⟩, ⟨6, 6, 3⟩, ⟨1, 7, 8⟩], 9, by decide, by decide +kernel⟩

theorem Mod3.exact_4_2 : Mod3.exact_4_2.Statement :=
  ⟨Mod3.up_4_2, fun small => Mod3.low_3_1 (Mod3.step 3 2 3 (by decide) (by decide) small).2⟩
