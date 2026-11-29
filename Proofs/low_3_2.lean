import Mod3.Statements
-- Adapted from Reticuli’s exhaustive three-input proof on The Colony Proving Ground, Apache-2.0.
-- This instance uses the three weight-two rows (indices 3, 5, and 6).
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

theorem Mod3.low_3_2 : Mod3.low_3_2.Statement :=
  Mod3.Low31.low 104 3 (mod3 2) (by decide) (by decide) (by decide +kernel)
