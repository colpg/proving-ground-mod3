import Mod3.Statements

/-!
No circuit of at most two gates decides whether the number of true inputs, among three, is a
multiple of three.

A wire is replaced by its table: the eight values it takes on the eight inputs, as the bits of a
number below 256. The inputs have the tables 170, 204 and 240, a wire that does not exist has the
table 0, and a gate's table follows from its truth table and the tables of the two wires it reads
(`gateTab`). A gate's truth table matters only through its four low bits, and the wires it reads
only through their tables, so after at most two gates the wire read at the output has one of
finitely many tables. The kernel lists them and finds that none is the table of the function,
129. The list of tables after one gate is checked to contain every such table, so nothing in it
is trusted.
-/

namespace Mod3.Low30Proof
open Mod3

/-- The table of a gate with truth table `o` that reads two wires with tables `ca` and `cb`. -/
def gateTab (o ca cb : Nat) : Nat :=
  (if o.testBit 0 then (ca ^^^ 255) &&& (cb ^^^ 255) else 0) |||
  (if o.testBit 1 then (ca ^^^ 255) &&& cb else 0) |||
  (if o.testBit 2 then ca &&& (cb ^^^ 255) else 0) |||
  (if o.testBit 3 then ca &&& cb else 0)

theorem testBit_255 (k : Nat) (hk : k < 8) : (255 : Nat).testBit k = true := by
  have : (255 : Nat) = 2 ^ 8 - 1 := rfl
  rw [this, Nat.testBit_two_pow_sub_one]
  simp [hk]

theorem testBit_ite (c : Prop) [Decidable c] (x k : Nat) :
    (if c then x else 0).testBit k = (decide c && x.testBit k) := by
  by_cases h : c <;> simp [h]

theorem testBit_gateTab (o ca cb k : Nat) (hk : k < 8) :
    (gateTab o ca cb).testBit k = o.testBit (2 * (ca.testBit k).toNat + (cb.testBit k).toNat) := by
  unfold gateTab
  simp only [Nat.testBit_or, testBit_ite, Nat.testBit_and, Nat.testBit_xor, testBit_255 k hk]
  cases ha : ca.testBit k <;> cases hb : cb.testBit k <;>
    cases h0 : o.testBit 0 <;> cases h1 : o.testBit 1 <;> cases h2 : o.testBit 2 <;>
    cases h3 : o.testBit 3 <;> simp_all

theorem gateTab_mod (o ca cb : Nat) : gateTab o ca cb = gateTab (o % 16) ca cb := by
  have h : ∀ j, j < 4 → (o % 16).testBit j = o.testBit j := by
    intro j hj
    have : (16 : Nat) = 2 ^ 4 := rfl
    rw [this, Nat.testBit_mod_two_pow]
    simp [hj]
  unfold gateTab
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

/-- The tables of the three inputs. -/
def base : List Nat := [170, 204, 240]

/-- The tables of all the wires of a circuit on three inputs. -/
def tabs (gs : List Gate) : List Nat :=
  gs.foldl (fun cs g => cs ++ [gateTab g.op (cs.getD g.a 0) (cs.getD g.b 0)]) base

theorem getD_append_single {α : Type} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : i < l.length
  · simp [h1, List.getElem?_append_left h1]
  · by_cases h2 : i = l.length
    · subst h2; simp
    · have h3 : (l ++ [x]).length ≤ i := by simp; omega
      simp [h1, h2, List.getElem?_eq_none h3]

/-- The values on the wires and the tables agree, wire by wire, on input `k`. -/
theorem run_tabs_gen (k : Nat) (hk : k < 8) :
    ∀ (gs : List Gate) (ws : List Bool) (cs : List Nat), ws.length = cs.length →
      (∀ i, ws.getD i false = (cs.getD i 0).testBit k) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.eval w]) ws).getD i false =
        ((gs.foldl (fun cs g => cs ++ [gateTab g.op (cs.getD g.a 0) (cs.getD g.b 0)]) cs).getD i 0).testBit k
  | [], ws, cs, _, h, i => h i
  | g :: gs, ws, cs, hl, h, i => by
    simp only [List.foldl_cons]
    apply run_tabs_gen k hk gs
    · simp [hl]
    · intro j
      rw [getD_append_single, getD_append_single, hl]
      by_cases h1 : j < cs.length
      · rw [if_pos h1, if_pos h1]; exact h j
      · by_cases h2 : j = cs.length
        · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
          unfold Gate.eval
          rw [testBit_gateTab _ _ _ k hk, ← h g.a, ← h g.b]
        · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
          simp

theorem bits_base (k : Nat) (hk : k < 8) (i : Nat) :
    (bits 3 k).getD i false = (base.getD i 0).testBit k := by
  by_cases hi : i < 3
  · have key : ∀ k, k < 8 → ∀ i, i < 3 → (bits 3 k).getD i false = (base.getD i 0).testBit k := by
      decide
    exact key k hk i hi
  · have h1 : (bits 3 k).length ≤ i := by simp [bits]; omega
    have h2 : base.length ≤ i := by simp [base]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem run_tabs (gs : List Gate) (k : Nat) (hk : k < 8) (i : Nat) :
    (run gs (bits 3 k)).getD i false = ((tabs gs).getD i 0).testBit k :=
  run_tabs_gen k hk gs (bits 3 k) base (by simp [bits, base]) (bits_base k hk) i

/-- Entry `i` of a list is in the list, or is the default. -/
theorem getD_mem (l : List Nat) (i : Nat) : l.getD i 0 ∈ l ++ [0] := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h]; simp [List.getElem_mem h]
  · rw [List.getElem?_eq_none (by omega)]; simp

/-- The tables one gate can make from the inputs, without repeats. -/
def level1 : List Nat :=
  [0, 3, 5, 10, 12, 15, 17, 34, 48, 51, 60, 63, 68, 80, 85, 90, 95, 102, 119, 136, 153, 160, 165, 170,
   175, 187, 192, 195, 204, 207, 221, 238, 240, 243, 245, 250, 252, 255]

/-- Whether a table is that of the function: bit `k` is whether `k` has a multiple of three ones. -/
def isTarget (c : Nat) : Prop := ∀ k, k < 8 → c.testBit k = (129 : Nat).testBit k

instance (c : Nat) : Decidable (isTarget c) := by unfold isTarget; infer_instance

theorem level1_complete :
    ∀ o, o < 16 → ∀ a ∈ base ++ [0], ∀ b ∈ base ++ [0], gateTab o a b ∈ level1 := by
  decide +kernel

theorem level2_misses :
    ∀ c ∈ level1, ∀ o, o < 16 → ∀ a ∈ base ++ [c] ++ [0], ∀ b ∈ base ++ [c] ++ [0],
      ¬ isTarget (gateTab o a b) := by
  decide +kernel

theorem small_misses : ∀ c ∈ base ++ [0] ++ level1, ¬ isTarget c := by
  decide +kernel

theorem target_of_computes (gs : List Gate) (out : Nat) (h : Computes 3 gs out (mod3 0)) :
    isTarget ((tabs gs).getD out 0) := by
  intro k hk
  have hc := h k (by simpa using hk)
  rw [run_tabs gs k hk] at hc
  rw [hc]
  have key : ∀ k, k < 8 → mod3 0 (bits 3 k) = (129 : Nat).testBit k := by decide
  exact key k hk

theorem small_of_base {x : Nat} (h : x ∈ base) : x ∈ base ++ [0] ++ level1 :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))

theorem small_of_zero : (0 : Nat) ∈ base ++ [0] ++ level1 :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))

theorem small_of_level1 {x : Nat} (h : x ∈ level1) : x ∈ base ++ [0] ++ level1 :=
  List.mem_append.mpr (Or.inr h)

end Mod3.Low30Proof

open Mod3 Mod3.Low30Proof in
theorem Mod3.low_3_0 : Mod3.low_3_0.Statement := by
  intro h
  obtain ⟨gs, out, hlen, hc⟩ := h
  have ht := target_of_computes gs out hc
  match gs, hlen with
  | [], _ =>
    have hm := getD_mem (tabs []) out
    simp only [tabs, List.foldl_nil, List.mem_append, List.mem_singleton] at hm ht
    rcases hm with hm | hm
    · exact small_misses _ (small_of_base hm) ht
    · rw [hm] at ht; exact small_misses _ small_of_zero ht
  | [g1], _ =>
    have hm := getD_mem (tabs [g1]) out
    simp only [tabs, List.foldl_cons, List.foldl_nil] at hm ht
    generalize hc1 : gateTab g1.op (base.getD g1.a 0) (base.getD g1.b 0) = c1 at hm ht
    have h1 : c1 ∈ level1 := by
      rw [← hc1, gateTab_mod]
      exact level1_complete _ (Nat.mod_lt _ (by omega)) _ (getD_mem base g1.a) _ (getD_mem base g1.b)
    generalize hx : (base ++ [c1]).getD out 0 = x at hm ht
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · exact small_misses _ (small_of_base hm) ht
    · rw [hm] at ht; exact small_misses _ (small_of_level1 h1) ht
    · rw [hm] at ht; exact small_misses _ small_of_zero ht
  | [g1, g2], _ =>
    have hm := getD_mem (tabs [g1, g2]) out
    simp only [tabs, List.foldl_cons, List.foldl_nil] at hm ht
    generalize hc1 : gateTab g1.op (base.getD g1.a 0) (base.getD g1.b 0) = c1 at hm ht
    have h1 : c1 ∈ level1 := by
      rw [← hc1, gateTab_mod]
      exact level1_complete _ (Nat.mod_lt _ (by omega)) _ (getD_mem base g1.a) _ (getD_mem base g1.b)
    have hb : ∀ i, (base ++ [c1]).getD i 0 ∈ base ++ [c1] ++ [0] := fun i => getD_mem _ i
    generalize hc2 : gateTab g2.op ((base ++ [c1]).getD g2.a 0) ((base ++ [c1]).getD g2.b 0) = c2 at hm ht
    generalize hx : (base ++ [c1] ++ [c2]).getD out 0 = x at hm ht
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · exact small_misses _ (small_of_base hm) ht
    · rw [hm] at ht; exact small_misses _ (small_of_level1 h1) ht
    · rw [hm, ← hc2, gateTab_mod] at ht
      exact level2_misses c1 h1 _ (Nat.mod_lt _ (by omega)) _ (hb g2.a) _ (hb g2.b) ht
    · rw [hm] at ht; exact small_misses _ small_of_zero ht
  | _ :: _ :: _ :: _, hlen => simp at hlen
