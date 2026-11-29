import Mod3.Statements
open Mod3

namespace Mod3.DualProof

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

/-- The same gate, for a circuit whose first `n` wires carry negated values. -/
def neg (n : Nat) (g : Gate) : Gate :=
  ⟨mkOp (fun p q => tab g.op (p != decide (g.a < n)) (q != decide (g.b < n))), g.a, g.b⟩

/-- `w'` is `w` with its first `n` values negated. -/
def Rel (n : Nat) (w w' : List Bool) : Prop :=
  w.length = w'.length ∧ n ≤ w.length ∧ ∀ i, w'.getD i false = (w.getD i false != decide (i < n))

theorem neg_eval {n : Nat} {w w' : List Bool} (h : Rel n w w') (g : Gate) :
    (neg n g).eval w' = g.eval w := by
  have ha := h.2.2 g.a
  have hb := h.2.2 g.b
  show tab (mkOp fun p q => tab g.op (p != decide (g.a < n)) (q != decide (g.b < n)))
      (w'.getD g.a false) (w'.getD g.b false) = tab g.op (w.getD g.a false) (w.getD g.b false)
  rw [tab_mkOp, ha, hb]
  cases w.getD g.a false <;> cases w.getD g.b false <;>
    cases decide (g.a < n) <;> cases decide (g.b < n) <;> rfl

theorem rel_snoc {n : Nat} {w w' : List Bool} (h : Rel n w w') (v : Bool) :
    Rel n (w ++ [v]) (w' ++ [v]) := by
  obtain ⟨hl, hn, hi⟩ := h
  refine ⟨by simp [hl], by simp; omega, ?_⟩
  intro i
  have := hi i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append] at this ⊢
  rcases Nat.lt_trichotomy i w.length with h1 | h1 | h1
  · have h1' : i < w'.length := hl ▸ h1
    simpa [h1, h1'] using this
  · have h1' : ¬ i < w'.length := by omega
    have h2 : ¬ i < w.length := by omega
    have h3 : ¬ i < n := by omega
    have e1 : i - w.length = 0 := by omega
    have e2 : i - w'.length = 0 := by omega
    simp [h1', h2, h3, e1, e2]
  · have h1' : ¬ i < w'.length := by omega
    have h2 : ¬ i < w.length := by omega
    have h3 : ¬ i < n := by omega
    simp [h1', h2, h3]
    rw [hl]

theorem run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [g.eval x]) := rfl

theorem rel_run {n : Nat} : ∀ (gs : List Gate) {w w' : List Bool}, Rel n w w' →
    Rel n (run gs w) (run (gs.map (neg n)) w')
  | [], _, _, h => h
  | g :: gs, w, w', h => by
    rw [run_cons, List.map_cons, run_cons, neg_eval h g]
    exact rel_run gs (rel_snoc h _)

theorem bits_length (n k : Nat) : (bits n k).length = n := by simp [bits]

theorem bits_getD (n k i : Nat) : (bits n k).getD i false = (decide (i < n) && k.testBit i) := by
  unfold bits
  by_cases h : i < n <;> simp [List.getD_eq_getElem?_getD, h]

theorem rel_bits {n k : Nat} (hk : k < 2 ^ n) : Rel n (bits n (2 ^ n - (k + 1))) (bits n k) := by
  refine ⟨by simp [bits_length], by simp [bits_length], ?_⟩
  intro i
  rw [bits_getD, bits_getD, Nat.testBit_two_pow_sub_succ hk]
  by_cases h : i < n <;> simp [h]

theorem count_not_add (f : Nat → Bool) : ∀ l : List Nat,
    (l.map fun i => !f i).count true + (l.map f).count true = l.length
  | [] => rfl
  | a :: l => by
    have := count_not_add f l
    cases h : f a <;> simp [h] <;> omega

theorem ones_compl {n k : Nat} (hk : k < 2 ^ n) :
    ones (bits n (2 ^ n - (k + 1))) + ones (bits n k) = n := by
  have e : bits n (2 ^ n - (k + 1)) = (List.range n).map fun i => !k.testBit i := by
    unfold bits
    apply List.map_congr_left
    intro i hi
    rw [Nat.testBit_two_pow_sub_succ hk]
    simp [List.mem_range.mp hi]
  rw [e]
  have := count_not_add (fun i => k.testBit i) (List.range n)
  simpa [ones, bits] using this

theorem run_getD_lt : ∀ (gs : List Gate) (x : List Bool) (i : Nat), i < x.length →
    (run gs x).getD i false = x.getD i false
  | [], _, _, _ => rfl
  | g :: gs, x, i, h => by
    rw [run_cons, run_getD_lt gs _ i (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]

theorem count_decide_eq (j : Nat) : ∀ n,
    ((List.range n).map fun i => decide (j = i)).count true = if j < n then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.count_append, count_decide_eq j n]
    by_cases h1 : j < n <;> by_cases h2 : j = n <;> simp [h1, h2] <;> omega

theorem ones_bits_zero (n : Nat) : ones (bits n 0) = 0 := by
  simp only [ones, bits, Nat.zero_testBit]
  rw [List.count_eq_zero]
  simp

theorem ones_bits_pow {n j : Nat} (hj : j < n) : ones (bits n (2 ^ j)) = 1 := by
  have := count_decide_eq j n
  simpa [ones, bits, Nat.testBit_two_pow, hj] using this

end Mod3.DualProof

open Mod3.DualProof in
theorem Mod3.dual : Mod3.dual.Statement := by
  intro n r s hn hr h
  obtain ⟨gs, out, hlen, hc⟩ := h
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  by_cases ho : out < n
  · exfalso
    have key : ∀ k, k < 2 ^ n → k.testBit out = mod3 r (bits n k) := by
      intro k hk
      have := hc k hk
      rw [run_getD_lt gs _ out (by rw [bits_length]; exact ho), bits_getD] at this
      simpa [ho] using this
    have h0 := key 0 hpos
    have h1 := key (2 ^ out) (Nat.pow_lt_pow_right (by decide) ho)
    have hj : ∃ j, j < n ∧ j ≠ out := by
      by_cases h : out = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    obtain ⟨j, hjn, hjo⟩ := hj
    have h2 := key (2 ^ j) (Nat.pow_lt_pow_right (by decide) hjn)
    simp [mod3, ones_bits_zero, ones_bits_pow ho, ones_bits_pow hjn, hjo] at h0 h1 h2
    omega
  · refine ⟨gs.map (neg n), out, by simpa using hlen, ?_⟩
    intro k hk
    have hk' : 2 ^ n - (k + 1) < 2 ^ n := by omega
    have R := rel_run gs (rel_bits hk)
    rw [R.2.2 out, hc _ hk']
    have hs := ones_compl hk
    simp only [mod3, ho, decide_false, Bool.bne_false]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    omega
