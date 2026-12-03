import Mod3.Statements
open Mod3
abbrev Tap.tap_free_sound.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) (rows : List (Nat × Bool)),
    tapFreeB n gs out rows = true → (∀ p : Nat × Bool, p ∈ rows → f (bits n p.1) = p.2) →
    TapFree n gs out f
abbrev Tap.tap_normalize_pair.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) (a b : Mod3.Tap),
    wiredFrom n gs = true → out < n + gs.length → ComputesTapped n gs out [a,b] f →
    ∃ u ∈ tapsOf gs out (n+gs.length), ∃ v ∈ tapsOf gs out (n+gs.length), ComputesTapped n gs out [u,v] f
abbrev Tap.tap_listed_sound.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) (rows : List (Nat × Bool)),
    tapFreeB n gs out rows = true → (∀ p ∈ rows, f (bits n p.1) = p.2) →
    ∀ u ∈ tapsOf gs out (n+gs.length), ∀ v ∈ tapsOf gs out (n+gs.length), ¬ComputesTapped n gs out [u,v] f
abbrev Tap.move_inputs.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (i j w : Nat), i < n → j < n →
    HasTaps n gs (sym w) → HasTaps n (swapWires i j gs) (sym w)
abbrev Tap.move_sides.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat),
    HasTaps n gs (sym w) → HasTaps n (swapSides k gs) (sym w)
abbrev Tap.move_table.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat),
    HasTaps n gs (sym w) → HasTaps n (trimTable k gs) (sym w)
abbrev Tap.move_complement.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat), wiredFrom n gs = true → k + 1 < gs.length →
    HasTaps n gs (sym w) → HasTaps n (complementGate n k gs) (sym w)
abbrev Tap.move_gates.Statement : Prop :=
  ∀ (n : Nat) (gs : List Gate) (k w : Nat), wiredFrom n gs = true → k + 2 < gs.length →
    (gs.getD (k + 1) ⟨0, 0, 0⟩).a ≠ n + k → (gs.getD (k + 1) ⟨0, 0, 0⟩).b ≠ n + k →
    HasTaps n gs (sym w) → HasTaps n (swapGates n k gs) (sym w)
abbrev Tap.reach_keeps_taps.Statement : Prop :=
  ∀ (n : Nat) (D D' : List Gate) (w : Nat), Reach n D D' → HasTaps n D (sym w) → HasTaps n D' (sym w)

namespace ModuloProofModule0
open Mod3

private def flipPlaces (m p q : Nat) :=
  if m.testBit p = m.testBit q then m else m ^^^ (2^p ||| 2^q)

private theorem atFlip (m p q j : Nat) (ne : p ≠ q) :
    (flipPlaces m p q).testBit j = m.testBit (swapNat p q j) := by
  classical
  by_cases same : m.testBit p = m.testBit q
  · simp only [flipPlaces,if_pos same,swapNat]
    split
    · next e => subst j;exact same
    · split
      · next e => subst j; exact same.symm
      · rfl
  · simp only [flipPlaces,if_neg same,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,swapNat]
    by_cases jp : j=p
    · subst j
      cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
    · by_cases jq : j=q
      · subst j
        cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
      · simp [jp,jq,Ne.symm jp,Ne.symm jq]

private theorem undo (i j k : Nat) : swapNat i j (swapNat i j k) = k := by
  by_cases a : k=i <;> by_cases b : k=j <;> by_cases c : i=j <;> simp_all [swapNat]

private theorem bounded (i j n k : Nat) (hi : i<n) (hj : j<n) : swapNat i j k < n ↔ k < n := by
  by_cases a : k=i <;> by_cases b : k=j <;> simp_all [swapNat]

private theorem freestanding (i j n : Nat) (hi : i<n) (hj : j<n) :
    ((List.range n).map (swapNat i j)).Perm (List.range n) := by
  have h : ((List.range n).map (swapNat i j)).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_range (n:=n)).imp
    intro a b ne e
    apply ne
    simpa only [undo] using congrArg (swapNat i j) e
  apply (List.perm_ext_iff_of_nodup h List.nodup_range).mpr
  intro x
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (bounded i j n a hi hj).mpr ha
  · intro hx
    exact ⟨_,(bounded i j n x hi hj).mpr hx,undo ..⟩

private def moveTap (i j : Nat) (t : Mod3.Tap) : Mod3.Tap :=
  {t with wire := swapNat i j t.wire}

private theorem readIn (ts : List Mod3.Tap) (i j p s : Nat) (v : Bool) :
    readAt (ts.map (moveTap i j)) p (swapNat i j s) v = readAt ts p s v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have inj : swapNat i j t.wire = swapNat i j s ↔ t.wire=s :=
      ⟨fun e => by simpa only [undo] using congrArg (swapNat i j) e, congrArg _⟩
    simp only [List.map_cons,moveTap,readAt,inj,Mod3.Tap.see,ih]

private def sameW (i j : Nat) (x y : List Bool) := ∀ k, x.getD (swapNat i j k) false = y.getD k false
private theorem appendW (i j : Nat) (x y : List Bool) (v : Bool) (len : x.length=y.length)
    (hi : i<x.length) (hj : j<x.length) (h : sameW i j x y) : sameW i j (x++[v]) (y++[v]) := by
  intro k
  by_cases hk : k<x.length
  · have h2 := (bounded i j x.length k hi hj).mpr hk
    have h3 : k<y.length := by omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,h2,h3] using h k
  · have e : swapNat i j k=k := by simp [swapNat,show k≠i by omega,show k≠j by omega]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,e,←len,hk]

private theorem runIn (ts : List Mod3.Tap) (i j u : Nat) (gs : List Gate) (x y : List Bool)
    (h : sameW i j x y) (len : x.length=y.length) (hi : i<x.length) (hj : j<x.length) :
    sameW i j (runTappedFrom (ts.map (moveTap i j)) u (swapWires i j gs) x) (runTappedFrom ts u gs y) := by
  induction gs generalizing u x y with
  | nil => exact h
  | cons g gs ih =>
    simp only [swapWires,List.map_cons,runTappedFrom]
    have e : (Gate.mk g.op (swapNat i j g.a) (swapNat i j g.b)).evalTapped (ts.map (moveTap i j)) u x = g.evalTapped ts u y := by
      simp only [Gate.evalTapped,h g.a,h g.b,readIn]
    rw [e]
    exact ih _ _ _ (appendW i j x y _ len hi hj h) (by simp [len]) (by simp;omega) (by simp;omega)

private theorem bitRead (n k u : Nat) : (bits n k).getD u false = (if u<n then k.testBit u else false) := by
  by_cases h : u<n <;> simp [bits,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem _root_.Tap.move_inputs : Tap.move_inputs.Statement := by
  intro n gs i j w hi hj prev
  by_cases eij : i=j
  · subst j
    have s (u : Nat) : swapNat i i u=u := by simp [swapNat]; grind
    simpa [swapWires,s] using prev
  cases gs with
  | nil => exact prev
  | cons g gs =>
    obtain ⟨a,b,old⟩ := prev
    refine ⟨moveTap i j a, moveTap i j b,?_⟩
    intro x hx
    let y := flipPlaces x i j % 2^n
    have hy : y < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have bit (u : Nat) (hu : u<n) : y.testBit u = x.testBit (swapNat i j u) := by simp [y,Nat.testBit_mod_two_pow,hu,atFlip _ _ _ _ eij]
    have perm : (bits n y).Perm (bits n x) := by
      have eq : bits n y = ((List.range n).map (swapNat i j)).map x.testBit := by
        simp only [bits,List.map_map]
        exact List.map_congr_left (fun u hu => bit u (List.mem_range.mp hu))
      rw [eq]
      exact (freestanding i j n hi hj).map _
    have related : sameW i j (bits n x) (bits n y) := by
      intro u
      simp only [bitRead]
      by_cases hu : u<n <;> simp [hu,bounded i j n u hi hj,bit]
    let out := n+(g::gs).length-1
    have fixed : swapNat i j out=out := by
      have t : n≤out := by simp [out]
      simp [swapNat,show out≠i by omega,show out≠j by omega]
    have lens (q : Nat) : (bits n q).length=n := by simp [bits]
    have run := runIn [a,b] i j 0 (g::gs) _ _ related (by simp [lens]) (by simpa [lens] using hi) (by simpa [lens] using hj) out
    rw [fixed] at run
    have output (v : Bool) : readAt ([a,b].map (moveTap i j)) (2*(g::gs).length) out v = readAt [a,b] (2*(g::gs).length) out v := by
      simpa only [fixed] using readIn [a,b] i j (2*(g::gs).length) out v
    have finish := old y hy
    change valueTapped _ _ _ _ = _
    simp only [valueTapped,show (swapWires i j (g::gs)).length=(g::gs).length by simp [swapWires]]
    change readAt ([a,b].map (moveTap i j)) _ out _ = _
    rw [output]
    exact (congrArg (readAt [a,b] (2*(g::gs).length) out) run).trans (finish.trans (congrArg w.testBit (perm.count_eq true)))


end ModuloProofModule0

namespace ModuloProofModule1
open Mod3

private def flipPlaces (m p q : Nat) :=
  if m.testBit p = m.testBit q then m else m ^^^ (2^p ||| 2^q)

private theorem atFlip (m p q j : Nat) (ne : p ≠ q) :
    (flipPlaces m p q).testBit j = m.testBit (swapNat p q j) := by
  classical
  by_cases same : m.testBit p = m.testBit q
  · simp only [flipPlaces,if_pos same,swapNat]
    split
    · next e => subst j;exact same
    · split
      · next e => subst j; exact same.symm
      · rfl
  · simp only [flipPlaces,if_neg same,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,swapNat]
    by_cases jp : j=p
    · subst j
      cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
    · by_cases jq : j=q
      · subst j
        cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
      · simp [jp,jq,Ne.symm jp,Ne.symm jq]

private def swapTap (p q : Nat) (t : Mod3.Tap) : Mod3.Tap :=
  {t with places := flipPlaces t.places p q}

private theorem readSwap (ts : List Mod3.Tap) (p q j src : Nat) (v : Bool) (ne : p≠q) :
    readAt (ts.map (swapTap p q)) j src v = readAt ts (swapNat p q j) src v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,readAt,swapTap,atFlip _ _ _ _ ne, Mod3.Tap.see,ih]

private theorem transpose (op : Nat) (a b : Bool) :
    (transposeOp op).testBit (2*a.toNat+b.toNat) = op.testBit (2*b.toNat+a.toNat) := by
  have b4_1 : Nat.testBit 4 1 = false := by decide
  have b9_1 : Nat.testBit 9 1 = false := by decide
  have b4_2 : Nat.testBit 4 2 = true := by decide
  have b9_2 : Nat.testBit 9 2 = false := by decide
  have b2_1 : Nat.testBit 2 1 = true := by decide
  have b4_3 : Nat.testBit 4 3 = false := by decide
  have b9_3 : Nat.testBit 9 3 = true := by decide
  have b2_2 : Nat.testBit 2 2 = false := by decide
  have b4_4 : Nat.testBit 4 4 = false := by decide
  cases a <;> cases b <;> simp [transposeOp,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] <;> simp [b4_1,b9_1,b4_2,b9_2,b2_1,b4_3,b9_3,b2_2,b4_4]

private def side (k i : Nat) (g : Gate) : Gate :=
  if i=k then ⟨transposeOp g.op,g.b,g.a⟩ else g

private theorem sideGate (ts : List Mod3.Tap) (k i : Nat) (g : Gate) (w : List Bool) :
    (side k i g).evalTapped (ts.map (swapTap (2*k) (2*k+1))) i w = g.evalTapped ts i w := by
  have ne : 2*k ≠ 2*k+1 := by omega
  by_cases eq : i=k
  · subst i
    simp only [side,if_pos rfl,Gate.evalTapped,readSwap _ _ _ _ _ _ ne,swapNat,if_pos rfl]
    simp only [show 2*k+1≠2*k by omega,if_false,ite_false]
    apply transpose
  · have a : 2*i≠2*k := by omega
    have b : 2*i≠2*k+1 := by omega
    have c : 2*i+1≠2*k := by omega
    have d : 2*i+1≠2*k+1 := by omega
    simp [side,eq,Gate.evalTapped,readSwap _ _ _ _ _ _ ne,swapNat,a,b,c,d]

private theorem sideRun (ts : List Mod3.Tap) (k i : Nat) (gs : List Gate) (w : List Bool) :
    runTappedFrom (ts.map (swapTap (2*k) (2*k+1))) i (gs.mapIdx (fun j => side k (i+j))) w =
    runTappedFrom ts i gs w := by
  induction gs generalizing i w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.mapIdx_cons,runTappedFrom,Nat.add_zero,sideGate]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using (ih (i+1) (w ++ [g.evalTapped ts i w]))

theorem _root_.Tap.move_sides : Tap.move_sides.Statement := by
  intro n gs k v premise
  by_cases hk : k < gs.length
  · obtain ⟨a,b,p⟩ := premise
    let f := swapTap (2*k) (2*k+1)
    refine ⟨f a,f b,?_⟩
    have len : (swapSides k gs).length = gs.length := by simp [swapSides]
    have same (x : List Bool) : runTappedFrom [f a,f b] 0 (swapSides k gs) x = runTappedFrom [a,b] 0 gs x := by
      have form : (fun j => side k (0+j)) = (fun i (g : Gate) => if i=k then (⟨transposeOp g.op,g.b,g.a⟩ : Gate) else g) := by funext j g; simp [side]
      have h := sideRun [a,b] k 0 gs x
      rw [form] at h
      exact h
    intro x hx
    change valueTapped [f a,f b] _ _ _ = _
    unfold valueTapped
    rw [len,same]
    have ne : 2*k≠2*k+1 := by omega
    have s1 : 2*gs.length ≠ 2*k := by omega
    have s2 : 2*gs.length ≠ 2*k+1 := by omega
    change readAt ([a,b].map f) _ _ _ = _
    rw [readSwap _ _ _ _ _ _ ne]
    simp only [swapNat,if_neg s1,if_neg s2]
    exact p x hx
  · have same : swapSides k gs = gs := by
      apply List.ext_getElem
      · simp [swapSides]
      · intro i h1 h2
        have ne : i≠k := by omega
        simp [swapSides,List.getElem_mapIdx,ne]
    rwa [same]

end ModuloProofModule1

namespace ModuloProofModule2
open Mod3

private theorem cutBits (op : Nat) (a b : Bool) :
    (op % 16).testBit (2*a.toNat + b.toNat) = op.testBit (2*a.toNat + b.toNat) := by
  change (op % 2^4).testBit _ = _
  rw [Nat.testBit_mod_two_pow]
  have low : 2*a.toNat + b.toNat < 4 := by cases a <;> cases b <;> decide
  simp [low]

private theorem trimSame (ts : List Mod3.Tap) (gs : List Gate)
    (f : Nat → Gate → Gate) (h : ∀ j g i w, (f j g).evalTapped ts i w = g.evalTapped ts i w)
    (i : Nat) (w : List Bool) :
    runTappedFrom ts i (gs.mapIdx f) w = runTappedFrom ts i gs w := by
  induction gs generalizing f i w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.mapIdx_cons,runTappedFrom,h]
    exact ih _ (fun j => h (j+1)) _ _

theorem _root_.Tap.move_table : Tap.move_table.Statement := by
  rintro n gs k w ⟨a,b,proof⟩
  refine ⟨a,b,?_⟩
  have eq (i : Nat) (xs : List Bool) :
      runTappedFrom [a,b] i (trimTable k gs) xs = runTappedFrom [a,b] i gs xs := by
    apply trimSame
    intro j g q vals
    by_cases h : j=k
    · simp only [h,ite_true,Gate.evalTapped]
      exact cutBits _ _ _
    · simp [h]
  intro x hx
  simpa only [valueTapped,show (trimTable k gs).length=gs.length by simp [trimTable],eq] using proof x hx

end ModuloProofModule2

namespace ModuloProofModule3
open Mod3

private def turn (op : Nat) (a b : Bool) := op.testBit (2*a.toNat+b.toNat)
private theorem flipLeft (op : Nat) (a b : Bool) : turn (flipA op) a b = turn op (!a) b := by
  cases a <;> cases b <;> simp [turn,flipA,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] <;> simp [show Nat.testBit 3 0 = true by decide,show Nat.testBit 3 1 = true by decide,show Nat.testBit 3 2 = false by decide,show Nat.testBit 3 3 = false by decide,show Nat.testBit 3 4 = false by decide,show Nat.testBit 3 5 = false by decide,show Nat.testBit 5 0 = true by decide,show Nat.testBit 5 1 = false by decide,show Nat.testBit 5 2 = true by decide,show Nat.testBit 5 3 = false by decide,show Nat.testBit 5 4 = false by decide,show Nat.testBit 5 5 = false by decide,show Nat.testBit 15 0 = true by decide,show Nat.testBit 15 1 = true by decide,show Nat.testBit 15 2 = true by decide,show Nat.testBit 15 3 = true by decide,show Nat.testBit 15 4 = false by decide,show Nat.testBit 15 5 = false by decide]
private theorem flipRight (op : Nat) (a b : Bool) : turn (flipB op) a b = turn op a (!b) := by
  cases a <;> cases b <;> simp [turn,flipB,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] <;> simp [show Nat.testBit 3 0 = true by decide,show Nat.testBit 3 1 = true by decide,show Nat.testBit 3 2 = false by decide,show Nat.testBit 3 3 = false by decide,show Nat.testBit 3 4 = false by decide,show Nat.testBit 3 5 = false by decide,show Nat.testBit 5 0 = true by decide,show Nat.testBit 5 1 = false by decide,show Nat.testBit 5 2 = true by decide,show Nat.testBit 5 3 = false by decide,show Nat.testBit 5 4 = false by decide,show Nat.testBit 5 5 = false by decide,show Nat.testBit 15 0 = true by decide,show Nat.testBit 15 1 = true by decide,show Nat.testBit 15 2 = true by decide,show Nat.testBit 15 3 = true by decide,show Nat.testBit 15 4 = false by decide,show Nat.testBit 15 5 = false by decide]
private theorem negateTable (op : Nat) (a b : Bool) : turn ((op%16)^^^15) a b = !turn op a b := by
  change ((op%2^4)^^^15).testBit _ = _
  rw [Nat.testBit_xor,Nat.testBit_mod_two_pow]
  cases a <;> cases b <;> simp [turn,show Nat.testBit 3 0 = true by decide,show Nat.testBit 3 1 = true by decide,show Nat.testBit 3 2 = false by decide,show Nat.testBit 3 3 = false by decide,show Nat.testBit 3 4 = false by decide,show Nat.testBit 3 5 = false by decide,show Nat.testBit 5 0 = true by decide,show Nat.testBit 5 1 = false by decide,show Nat.testBit 5 2 = true by decide,show Nat.testBit 5 3 = false by decide,show Nat.testBit 5 4 = false by decide,show Nat.testBit 5 5 = false by decide,show Nat.testBit 15 0 = true by decide,show Nat.testBit 15 1 = true by decide,show Nat.testBit 15 2 = true by decide,show Nat.testBit 15 3 = true by decide,show Nat.testBit 15 4 = false by decide,show Nat.testBit 15 5 = false by decide]

private def cv (q s : Nat) (v : Bool) : Bool := if s=q then !v else v
private def ct (q : Nat) (t : Mod3.Tap) : Mod3.Tap :=
  {t with sub := if t.wire=q then (if t.sub=0 then 1 else if t.sub=1 then 0 else t.sub) else t.sub}
private theorem readC (ts : List Mod3.Tap) (q p s : Nat) (v : Bool) :
    readAt (ts.map (ct q)) p s (cv q s v) = cv q s (readAt ts p s v) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.wire=s ∧ t.places.testBit p=true
    · by_cases hq : s=q <;> by_cases z : t.sub=0 <;> by_cases o : t.sub=1 <;>
        simp_all [readAt,ct,cv,Mod3.Tap.see]
    · simp only [List.map_cons,ct,readAt,if_neg h,ih]

private def twin (n k i : Nat) (g : Gate) : Gate :=
  if i=k then ⟨(g.op%16)^^^15,g.a,g.b⟩
  else ⟨(if g.b=n+k then flipB else id) ((if g.a=n+k then flipA else id) g.op),g.a,g.b⟩
private def related (q : Nat) (x y : List Bool) := ∀ u, u<x.length → x.getD u false=cv q u (y.getD u false)
private theorem one (n k i : Nat) (ts : List Mod3.Tap) (g : Gate) (x y : List Bool)
    (h : related (n+k) x y) (hx : x.length=n+i) (ha : g.a<n+i) (hb : g.b<n+i) :
    (twin n k i g).evalTapped (ts.map (ct (n+k))) i x = cv (n+k) (n+i) (g.evalTapped ts i y) := by
  have ra := h g.a (by omega)
  have rb := h g.b (by omega)
  by_cases ik : i=k
  · subst i
    have na : g.a≠n+k := by omega
    have nb : g.b≠n+k := by omega
    simp only [twin,ite_true,Gate.evalTapped,ra,rb,readC]
    simp only [cv,ite_true,if_neg na,if_neg nb]
    apply negateTable
  · have u : n+i≠n+k := by omega
    simp only [twin,if_neg ik,Gate.evalTapped,ra,rb,readC]
    change turn _ (cv _ _ _) (cv _ _ _) = cv _ _ (turn _ _ _)
    by_cases a : g.a=n+k <;> by_cases b : g.b=n+k <;> simp [cv,u,ik,a,b,flipLeft,flipRight]

private theorem push (q : Nat) (x y : List Bool) (v : Bool) (h : related q x y) (e : x.length=y.length) :
    related q (x++[cv q x.length v]) (y++[v]) := by
  intro u hu
  by_cases b : u<x.length
  · have d : u<y.length := by omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,b,d] using h u b
  · have eq : u=x.length := by simp at hu;omega
    subst u
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,e]

private theorem runC (n k i : Nat) (ts : List Mod3.Tap) (gs : List Gate) (x y : List Bool)
    (hw : wiredFrom (n+i) gs=true) (h : related (n+k) x y) (hx : x.length=n+i) (hy : y.length=n+i) :
    related (n+k) (runTappedFrom (ts.map (ct (n+k))) i (gs.mapIdx (fun j => twin n k (i+j))) x)
      (runTappedFrom ts i gs y) := by
  induction gs generalizing i x y with
  | nil => exact h
  | cons g gs ih =>
    simp [wiredFrom] at hw
    obtain ⟨⟨a,b⟩,w⟩ := hw
    simp only [List.mapIdx_cons, Nat.add_zero,runTappedFrom,one n k i ts g x y h hx a b]
    have inc := push (n+k) x y (g.evalTapped ts i y) h (by omega)
    rw [hx] at inc
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (i+1) _ _ (by simpa [Nat.add_assoc] using w) inc (by simp [hx,Nat.add_assoc]) (by simp [hy,Nat.add_assoc])

private theorem lenR (ts : List Mod3.Tap) (i : Nat) (gs : List Gate) (x : List Bool) :
    (runTappedFrom ts i gs x).length=x.length+gs.length := by
  induction gs generalizing i x with
  | nil => simp [runTappedFrom]
  | cons g gs ih => simp [runTappedFrom,ih];omega

theorem _root_.Tap.move_complement : Tap.move_complement.Statement := by
  rintro n gs k w hw hk ⟨a,b,old⟩
  refine ⟨ct (n+k) a,ct (n+k) b,?_⟩
  intro z hz
  let x := bits n z
  have hx : x.length=n := by simp [x,bits]
  have base : related (n+k) x x := by
    intro u hu
    have ne : u≠n+k := by omega
    simp [cv,ne]
  have shape : (fun j => twin n k (0+j)) = (fun i (g : Gate) => if i=k then (⟨(g.op%16)^^^15,g.a,g.b⟩ : Gate) else ⟨(if g.b=n+k then flipB else id) ((if g.a=n+k then flipA else id) g.op),g.a,g.b⟩) := by funext j g;simp [twin]
  have run := runC n k 0 [a,b] gs x x (by simpa using hw) base (by simpa using hx) (by simpa using hx)
  rw [shape] at run
  let out := n+gs.length-1
  have valid : out<n+gs.length := by dsimp [out];omega
  have diff : out≠n+k := by dsimp [out];omega
  have len : (complementGate n k gs).length=gs.length := by simp [complementGate]
  change related (n+k) (runTappedFrom ([a,b].map (ct (n+k))) 0 (complementGate n k gs) x) _ at run
  have wire := run out (by simpa [lenR,hx,len] using valid)
  change valueTapped _ _ _ _ = _
  simp only [valueTapped,len]
  change readAt ([a,b].map (ct (n+k))) _ out ((runTappedFrom ([a,b].map (ct (n+k))) 0 (complementGate n k gs) x).getD out false) = _
  rw [wire,readC]
  simp only [cv,if_neg diff]
  exact old z hz

end ModuloProofModule3

namespace ModuloProofModule4
open Mod3

private def flipPlaces (m p q : Nat) :=
  if m.testBit p = m.testBit q then m else m ^^^ (2^p ||| 2^q)

private theorem atFlip (m p q j : Nat) (ne : p ≠ q) :
    (flipPlaces m p q).testBit j = m.testBit (swapNat p q j) := by
  classical
  by_cases same : m.testBit p = m.testBit q
  · simp only [flipPlaces,if_pos same,swapNat]
    split
    · next e => subst j;exact same
    · split
      · next e => subst j; exact same.symm
      · rfl
  · simp only [flipPlaces,if_neg same,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,swapNat]
    by_cases jp : j=p
    · subst j
      cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
    · by_cases jq : j=q
      · subst j
        cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
      · simp [jp,jq,Ne.symm jp,Ne.symm jq]

private theorem undo (i j k : Nat) : swapNat i j (swapNat i j k) = k := by
  by_cases a : k=i <;> by_cases b : k=j <;> by_cases c : i=j <;> simp_all [swapNat]

private theorem bounded (i j n k : Nat) (hi : i<n) (hj : j<n) : swapNat i j k < n ↔ k < n := by
  by_cases a : k=i <;> by_cases b : k=j <;> simp_all [swapNat]

private def sameW (i j : Nat) (x y : List Bool) := ∀ k, x.getD (swapNat i j k) false = y.getD k false
private theorem appendW (i j : Nat) (x y : List Bool) (v : Bool) (len : x.length=y.length)
    (hi : i<x.length) (hj : j<x.length) (h : sameW i j x y) : sameW i j (x++[v]) (y++[v]) := by
  intro k
  by_cases hk : k<x.length
  · have h2 := (bounded i j x.length k hi hj).mpr hk
    have h3 : k<y.length := by omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,h2,h3] using h k
  · have e : swapNat i j k=k := by simp [swapNat,show k≠i by omega,show k≠j by omega]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,e,←len,hk]


private def slot (d p : Nat) :=
  swapNat (2*d) (2*d+2) (swapNat (2*d+1) (2*d+3) p)
private theorem slotEven (d p : Nat) : slot d (2*p) = 2*(swapNat d (d+1) p) := by
  simp only [slot,swapNat]
  grind
private theorem slotOdd (d p : Nat) : slot d (2*p+1) = 2*(swapNat d (d+1) p)+1 := by
  simp only [slot,swapNat]
  grind
private def permTap (n d : Nat) (t : Mod3.Tap) : Mod3.Tap :=
  {t with wire := swapNat (n+d) (n+d+1) t.wire,
          places := flipPlaces (flipPlaces t.places (2*d) (2*d+2)) (2*d+1) (2*d+3)}
private theorem readPerm (ts : List Mod3.Tap) (n d p s : Nat) (v : Bool) :
    readAt (ts.map (permTap n d)) p (swapNat (n+d) (n+d+1) s) v =
    readAt ts (slot d p) s v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have inj : swapNat (n+d) (n+d+1) t.wire = swapNat (n+d) (n+d+1) s ↔ t.wire=s :=
      ⟨fun e => by simpa only [undo] using congrArg (swapNat (n+d) (n+d+1)) e,congrArg _⟩
    simp only [List.map_cons,readAt,permTap,inj,atFlip _ _ _ _ (show 2*d+1≠2*d+3 by omega),
      atFlip _ _ _ _ (show 2*d≠2*d+2 by omega),Mod3.Tap.see,ih,slot] <;> rfl

private def mapped (n d : Nat) (g : Gate) : Gate :=
  ⟨g.op,swapNat (n+d) (n+d+1) g.a,swapNat (n+d) (n+d+1) g.b⟩
private theorem gateEq (ts : List Mod3.Tap) (n d u i : Nat) (g : Gate) (x y : List Bool)
    (pi : swapNat d (d+1) u=i)
    (a : x.getD (swapNat (n+d) (n+d+1) g.a) false=y.getD g.a false)
    (b : x.getD (swapNat (n+d) (n+d+1) g.b) false=y.getD g.b false) :
    (mapped n d g).evalTapped (ts.map (permTap n d)) u x = g.evalTapped ts i y := by
  simp only [mapped,Gate.evalTapped,a,b,readPerm,slotEven,slotOdd,pi]

private theorem staticWire (i s : Nat) (h : s<i) : swapNat i (i+1) s=s := by
  simp [swapNat,show s≠i by omega,show s≠i+1 by omega]

private theorem later (ts : List Mod3.Tap) (n d u : Nat) (gs : List Gate) (x y : List Bool)
    (hu : d+1<u) (h : sameW (n+d) (n+d+1) x y) (hx : x.length=n+u) (hy : y.length=n+u) :
    sameW (n+d) (n+d+1) (runTappedFrom (ts.map (permTap n d)) u (swapWires (n+d) (n+d+1) gs) x)
      (runTappedFrom ts u gs y) := by
  induction gs generalizing u x y with
  | nil => exact h
  | cons g gs ih =>
    change sameW _ _ (runTappedFrom _ (u+1) (swapWires _ _ gs) (x++[(mapped n d g).evalTapped _ u x])) (runTappedFrom _ (u+1) gs (y++[_]))
    have pi : swapNat d (d+1) u=u := by simp [swapNat,show u≠d by omega,show u≠d+1 by omega]
    rw [gateEq ts n d u u g x y pi (h g.a) (h g.b)]
    apply ih _ _ _ (by omega)
    · exact appendW _ _ _ _ _ (by omega) (by omega) (by omega) h
    · simp [hx,Nat.add_assoc]
    · simp [hy,Nat.add_assoc]

private theorem pairWire (q : Nat) (x : List Bool) (hx : x.length=q) (a b : Bool) :
    sameW q (q+1) ((x++[b])++[a]) ((x++[a])++[b]) := by
  intro s
  by_cases h : s<q
  · simp [staticWire q s h,List.getD_eq_getElem?_getD,List.getElem?_append,hx,h,Nat.lt_succ_of_lt h]
  · by_cases a0 : s=q
    · subst s;simp [swapNat,List.getD_eq_getElem?_getD,List.getElem?_append,hx]
    · by_cases a1 : s=q+1
      · subst s;simp [swapNat,List.getD_eq_getElem?_getD,List.getElem?_append,hx]
      · have big : q+2≤s := by omega
        have r : ¬s<q+1 := by omega
        have t : ¬s-q<2 := by omega
        simp [swapNat,a0,a1,List.getD_eq_getElem?_getD,List.getElem?_append,hx,h,r,t]

private theorem pullBelow (x : List Bool) (u : Nat) (v : Bool) (h : u<x.length) :
    (x++[v]).getD u false=x.getD u false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,h]

private theorem before (ts : List Mod3.Tap) (n d p rem : Nat) (gs : List Gate) (x : List Bool)
    (eq : p+rem=d) (bound : rem+2<gs.length) (hx : x.length=n+p)
    (hw : wiredFrom (n+p) gs=true)
    (a : (gs.getD (rem+1) ⟨0,0,0⟩).a≠n+d) (b : (gs.getD (rem+1) ⟨0,0,0⟩).b≠n+d) :
    sameW (n+d) (n+d+1)
      (runTappedFrom (ts.map (permTap n d)) p (swapAt rem (swapWires (n+d) (n+d+1) gs)) x)
      (runTappedFrom ts p gs x) := by
  induction rem generalizing p gs x with
  | succ k ih =>
    cases gs with
    | nil => simp at bound
    | cons g gs =>
      simp [wiredFrom] at hw
      obtain ⟨⟨ha,hb⟩,tail⟩ := hw
      have a' : g.a<n+d := by omega
      have b' : g.b<n+d := by omega
      have pi : swapNat d (d+1) p=p := staticWire _ _ (by omega)
      have ge := gateEq ts n d p p g x x pi (by rw [staticWire _ _ a']) (by rw [staticWire _ _ b'])
      change sameW _ _ (runTappedFrom _ (p+1) (swapAt k (swapWires _ _ gs)) (x++[(mapped n d g).evalTapped _ p x])) (runTappedFrom ts (p+1) gs (x++[_]))
      rw [ge]
      exact ih (p+1) gs _ (by omega) (by simp at bound;omega) (by simp [hx,Nat.add_assoc]) (by simpa [Nat.add_assoc] using tail) a b
  | zero =>
    simp at eq;subst p
    cases gs with
    | nil => simp at bound
    | cons g gs =>
      cases gs with
      | nil => simp at bound
      | cons h rest =>
        simp [wiredFrom] at hw
        obtain ⟨⟨ga,gb⟩,⟨ha,hb⟩,tail⟩ := hw
        change h.a≠n+d at a
        change h.b≠n+d at b
        have ha' : h.a<n+d := by omega
        have hb' : h.b<n+d := by omega
        let v := g.evalTapped ts d x
        let z := h.evalTapped ts (d+1) x
        have front : (mapped n d h).evalTapped (ts.map (permTap n d)) d x = z :=
          gateEq ts n d d (d+1) h x x (by simp [swapNat]) (by rw [staticWire _ _ ha']) (by rw [staticWire _ _ hb'])
        have back : (mapped n d g).evalTapped (ts.map (permTap n d)) (d+1) (x++[z]) = v :=
          gateEq ts n d (d+1) d g _ x (by simp [swapNat]) (by rw [staticWire _ _ ga,pullBelow _ _ _ (by omega)]) (by rw [staticWire _ _ gb,pullBelow _ _ _ (by omega)])
        have old : h.evalTapped ts (d+1) (x++[v])=z := by
          simp only [z,Gate.evalTapped,pullBelow _ _ _ (show h.a<x.length by omega),pullBelow _ _ _ (show h.b<x.length by omega)]
        change sameW _ _ (runTappedFrom _ (d+1+1) (swapWires _ _ rest) ((x++[(mapped n d h).evalTapped _ d x])++[(mapped n d g).evalTapped _ (d+1) (x++[(mapped n d h).evalTapped _ d x])])) (runTappedFrom ts (d+1+1) rest ((x++[v])++[h.evalTapped ts (d+1) (x++[v])]))
        rw [front,back,old]
        exact later ts n d _ rest _ _ (by omega) (pairWire _ _ hx v z) (by simp [hx];omega) (by simp [hx];omega)

private theorem swapLen (k : Nat) (gs : List Gate) : (swapAt k gs).length=gs.length := by
  induction k generalizing gs with
  | zero => cases gs with
            | nil => rfl
            | cons g gs => cases gs <;> rfl
  | succ k ih => cases gs with
                 | nil => rfl
                 | cons g gs => simp [swapAt,ih]

theorem _root_.Tap.move_gates : Tap.move_gates.Statement := by
  rintro n gs k w wire lim a b ⟨t,u,old⟩
  refine ⟨permTap n k t,permTap n k u,?_⟩
  intro z hz
  let out := n+gs.length-1
  have fix : swapNat (n+k) (n+k+1) out=out := by
    dsimp [out];simp [swapNat,show n+gs.length-1≠n+k by omega,show n+gs.length-1≠n+k+1 by omega]
  have last : slot k (2*gs.length)=2*gs.length := by
    rw [slotEven];simp [swapNat,show gs.length≠k by omega,show gs.length≠k+1 by omega]
  have len : (swapGates n k gs).length=gs.length := by simp [swapGates,swapLen,swapWires]
  have run := before [t,u] n k 0 k gs (bits n z) (by simp) lim (by simp [bits]) (by simpa using wire) a b out
  rw [fix] at run
  have final (v : Bool) : readAt ([t,u].map (permTap n k)) (2*gs.length) out v=readAt [t,u] (2*gs.length) out v := by
    simpa only [fix,last] using readPerm [t,u] n k (2*gs.length) out v
  change valueTapped _ _ _ _ = _
  simp only [valueTapped,len]
  exact (congrArg (readAt ([t,u].map (permTap n k)) (2*gs.length) out) run).trans ((final _).trans (old z hz))

end ModuloProofModule4

namespace ModuloProofModule5
open Mod3

theorem _root_.Tap.reach_by_moves (h1 : Tap.move_inputs.Statement) (h2 : Tap.move_sides.Statement) (h3 : Tap.move_table.Statement)
    (h4 : Tap.move_complement.Statement) (h5 : Tap.move_gates.Statement) :
    Tap.reach_keeps_taps.Statement := by
  intro n D D' w hr
  induction hr with
  | here gs => exact id
  | next hm _ ih =>
    intro ht
    apply ih
    cases hm with
    | inputs i j hi hj => exact h1 n _ i j w hi hj ht
    | sides k => exact h2 n _ k w ht
    | table k => exact h3 n _ k w ht
    | complement k hw hk => exact h4 n _ k w hw hk ht
    | gates k hw hk ha hb => exact h5 n _ k w hw hk ha hb ht

end ModuloProofModule5

namespace ModuloProofModule6
-- The closing proof of cut reach_by_moves: written from names, and judged like any other answer.

theorem _root_.Tap.reach_keeps_taps : Tap.reach_keeps_taps.Statement := Tap.reach_by_moves Tap.move_inputs Tap.move_sides Tap.move_table Tap.move_complement Tap.move_gates

end ModuloProofModule6

namespace ModuloProofModule7
open Mod3
private def mask (ps : List Nat) (m : Nat) : Nat :=
  match ps with
  | [] => 0
  | p::tail => if m.testBit p then mask tail m ||| (1<<<p) else mask tail m

private theorem memberMask (ps : List Nat) (m : Nat) : mask ps m ∈ subsets ps := by
  induction ps with
  | nil => simp [mask,subsets]
  | cons p ps ih =>
    unfold mask; split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

private theorem atMask (ps : List Nat) (m u : Nat) :
    (mask ps m).testBit u = (decide (u∈ps) && m.testBit u) := by
  induction ps with
  | nil => simp [mask]
  | cons p ps ih =>
    by_cases h : u=p
    · subst u;cases b : m.testBit p <;> simp [mask,b,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]
    · cases b : m.testBit p <;> simp [mask,b,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih,h,Ne.symm h]

private def substCode (s : Nat) := if s=0 then 0 else if s=1 then 1 else 2
private def canon (gs : List Gate) (out W : Nat) (a : Mod3.Tap) : Mod3.Tap :=
  let m := mask (placesOf gs out a.wire) a.places
  if a.wire<W ∧ m≠0 then ⟨a.wire,m,substCode a.sub⟩ else ⟨0,0,0⟩

private theorem listed (gs : List Gate) (out W : Nat) (a : Mod3.Tap) : canon gs out W a ∈ tapsOf gs out W := by
  unfold canon
  dsimp only
  split
  · next h =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a.wire,List.mem_range.mpr h.1,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨_,List.mem_filter.mpr ⟨memberMask _ _,by simpa using h.2⟩,?_⟩
      by_cases z : a.sub=0 <;> by_cases o : a.sub=1 <;> simp [substCode,z,o]
  · exact List.mem_cons_self

private def pick (t : Mod3.Tap) (p s : Nat) (v fallback : Bool) :=
  if t.wire=s ∧ t.places.testBit p=true then t.see v else fallback
private theorem samePick (gs : List Gate) (out W : Nat) (a : Mod3.Tap) (p s : Nat) (v fallback : Bool)
    (hs : s<W) (hp : p∈placesOf gs out s) : pick (canon gs out W a) p s v fallback=pick a p s v fallback := by
  by_cases w : a.wire=s
  · have mem : p∈placesOf gs out a.wire := w ▸ hp
    have h := atMask (placesOf gs out a.wire) a.places p
    simp [mem] at h
    by_cases z : mask (placesOf gs out a.wire) a.places=0
    · rw [z] at h
      have f : a.places.testBit p=false := by simpa using h.symm
      simp only [canon,z,ne_eq,not_true_eq_false, and_false,ite_false,pick,f,Nat.zero_testBit];simp
    · have pos : a.wire<W := by omega
      by_cases z0 : a.sub=0 <;> by_cases z1 : a.sub=1 <;>
        simp only [canon,if_pos (And.intro pos z),pick,h,Mod3.Tap.see,substCode] <;> simp [z0,z1]
  · unfold canon;dsimp only
    split <;> simp [pick,w]

private theorem pairRead (gs : List Gate) (out W : Nat) (a b : Mod3.Tap) (p s : Nat) (v : Bool)
    (hs : s<W) (hp : p∈placesOf gs out s) :
    readAt [canon gs out W a,canon gs out W b] p s v=readAt [a,b] p s v := by
  change pick _ p s v (pick _ p s v v)=pick _ p s v (pick _ p s v v)
  rw [samePick gs out W b p s v v hs hp,samePick gs out W a p s v _ hs hp]

private theorem relevant (gs : List Gate) (i : Nat) (x : List Bool) (ts us : List Mod3.Tap)
    (agree : ∀ s p, p∈placesFrom i gs s → ∀ v, readAt ts p s v=readAt us p s v) :
    runTappedFrom ts i gs x=runTappedFrom us i gs x := by
  induction gs generalizing i x with
  | nil => rfl
  | cons g gs ih =>
    have a := agree g.a (2*i) (by simp [placesFrom])
    have b := agree g.b (2*i+1) (by simp [placesFrom])
    have eq : g.evalTapped ts i x=g.evalTapped us i x := by simp only [Gate.evalTapped,a,b]
    simp only [runTappedFrom,eq]
    apply ih
    intro s p hp
    exact agree s p (by simp [placesFrom,hp])

private theorem wireBound (gs : List Gate) (n i s p : Nat) (w : wiredFrom n gs=true) (mem : p∈placesFrom i gs s) : s<n+gs.length := by
  induction gs generalizing n i with
  | nil => simp [placesFrom] at mem
  | cons g gs ih =>
    simp [wiredFrom] at w
    have tail : p∈placesFrom (i+1) gs s ∨ g.a=s ∨ g.b=s := by
      by_cases a : g.a=s <;> by_cases b : g.b=s <;> simp_all [placesFrom]
    rcases tail with tail | a | b
    · have := ih (n+1) (i+1) w.2 tail
      simp;omega
    · simp;omega
    · simp;omega

theorem _root_.Tap.tap_normalize_pair : Tap.tap_normalize_pair.Statement := by
  intro n gs out f a b hw ho old
  let W := n+gs.length
  let c := canon gs out W
  refine ⟨c a,listed ..,c b,listed ..,?_⟩
  intro z hz
  have run := relevant gs 0 (bits n z) [c a,c b] [a,b] (by
    intro s p mem v
    exact pairRead gs out W a b p s v (wireBound gs n 0 s p hw mem) (List.mem_append_left _ mem))
  have last (v : Bool) := pairRead gs out W a b (2*gs.length) out v ho (by simp [placesOf])
  change valueTapped _ _ _ _ = _
  unfold valueTapped
  rw [run,last]
  exact old z hz

end ModuloProofModule7

namespace ModuloProofModule8
-- Direct correctness proof of the listed-tap checker, with the compiler and semantics from this goal.
namespace KardashevListedLanes
open Mod3
structure Frame where
  count : Nat
  all : Nat
  gates : List SGate
  output : Nat
  one : Nat
  complement : Nat
  mask : Nat

def frame (n : Nat) (gs : List Gate) (out : Nat) : Frame :=
  let L := gs.length
  let W := n+L
  let fan := fanoutsP out gs
  offsetsK fan W W 1 0 fun off t =>
    let all := (1<<<(t*t))-1
    let blk := (1<<<t)-1
    let low := lowBits t t
    prepareK n t all blk low fan off 0 0 gs fun cnt sgs =>
      selK t all blk low ((off>>>(32*out)) &&& 0xFFFFFFFF) ((fan>>>(8*out)) &&& 255) ((cnt>>>(8*out)) &&& 255) fun a b c =>
        ⟨t,all,sgs,W-1-out,a,b,c⟩

def read (lane a b c : Nat) (v : Bool) : Bool :=
  a.testBit lane || (b.testBit lane ^^ (v && c.testBit lane))
def gate (lane : Nat) (g : SGate) (xs : List Bool) : Bool :=
  let a := read lane g.ka1 g.kac g.kax (xs.getD g.ia false)
  let b := read lane g.kb1 g.kbc g.kbx (xs.getD g.ib false)
  (g.m0.testBit lane ^^ (b && g.x01.testBit lane)) ^^ (a && (g.m02.testBit lane ^^ (b && g.xx.testBit lane)))
def runOne (lane : Nat) : List SGate → List Bool → List Bool
  | [],xs => xs
  | g::gs,xs => runOne lane gs (gate lane g xs::xs)
def value (p : Frame) (n lane r : Nat) : Bool :=
  read lane p.one p.complement p.mask ((runOne lane p.gates (bits n r).reverse).getD p.output false)
end KardashevListedLanes
abbrev KardashevListedCase.scalar.Statement : Prop :=
  ∀ (p : KardashevListedLanes.Frame) (n lane : Nat) (rows : List (Nat × Bool)),
    p.all.testBit lane = true → (∀ q ∈ rows, KardashevListedLanes.value p n lane q.1 = q.2) →
    (Mod3.surviveS p.all n p.gates p.output p.one p.complement p.mask rows p.all).testBit lane = true

abbrev KardashevListedCase.pair.Statement : Prop :=
  ∀ (n : Nat) (gs : List Mod3.Gate) (out : Nat), Mod3.wiredFrom n gs = true →
    out < n + gs.length → gs.length ≤ 100 → (KardashevListedLanes.frame n gs out).count < 2^32 →
    ∀ a ∈ Mod3.tapsOf gs out (n+gs.length), ∀ b ∈ Mod3.tapsOf gs out (n+gs.length),
    ∃ lane, (KardashevListedLanes.frame n gs out).all.testBit lane = true ∧
      ∀ r, KardashevListedLanes.value (KardashevListedLanes.frame n gs out) n lane r =
        Mod3.valueTapped [a,b] gs out (Mod3.bits n r)
open Mod3 KardashevListedLanes
private theorem withVal {α : Type} (v : Nat) (f : Nat → α) : withNat v f=f v := by cases v <;> rfl
private theorem wire (xs : List Nat) (i lane : Nat) :
    (nth xs i).testBit lane=(xs.map (fun v => v.testBit lane)).getD i false := by
  induction xs generalizing i with
  | nil => cases i <;> simp [nth]
  | cons v xs ih => cases i <;> simp [nth,ih,List.getD_eq_getElem?_getD]

private theorem rc (a b c v lane : Nat) : (a ||| (b ^^^ (v &&& c))).testBit lane =
    read lane a b c (v.testBit lane) := by simp [KardashevListedLanes.read,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
private theorem xorB (a b j : Nat) : (Nat.xor a b).testBit j=(a.testBit j ^^ b.testBit j) := Nat.testBit_xor a b j
private theorem andB (a b j : Nat) : (Nat.land a b).testBit j=(a.testBit j && b.testBit j) := Nat.testBit_and a b j
private theorem orB (a b j : Nat) : (Nat.lor a b).testBit j=(a.testBit j || b.testBit j) := Nat.testBit_or a b j
private theorem projRun (gs : List SGate) (xs : List Nat) (lane : Nat) :
    (runS gs xs).map (fun v => v.testBit lane)=runOne lane gs (xs.map (fun v => v.testBit lane)) := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [runS,withVal,runOne,ih,List.map_cons]
    congr 2
    simp only [gate,xorB,andB,orB,KardashevListedLanes.read,wire]
private theorem bitInput (m n i lane : Nat) (hm : m.testBit lane=true) :
    (bitAll m n i).testBit lane=n.testBit i := by
  have h : (n>>>i)%2<2 := Nat.mod_lt _ (by decide)
  have e : n.testBit i = decide ((n>>>i)%2=1) := by simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  by_cases z : (n>>>i)%2=1
  · simp [bitAll,hm,z,e]
  · have zero : (n>>>i)%2=0 := by omega
    simp [bitAll,zero,e]
private theorem projInput (m n r lane : Nat) (hm : m.testBit lane=true) :
    (inputsS m r n).map (fun v => v.testBit lane)=(bits n r).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [inputsS,List.map_cons,bitInput _ _ _ _ hm,ih,bits,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
private theorem agrees (p : Frame) (n lane r : Nat) (hm : p.all.testBit lane=true) :
    (agreeS p.all n p.gates p.output p.one p.complement p.mask r (value p n lane r)).testBit lane=true := by
  have readEq : (p.one ||| (p.complement ^^^ (nth (runS p.gates (inputsS p.all r n)) p.output &&& p.mask))).testBit lane=value p n lane r := by
    simp only [value,rc,wire,projRun,projInput _ _ _ _ hm]
  cases v : value p n lane r <;> simp [agreeS,Nat.testBit_xor,readEq,v,hm]

theorem KardashevListedCase.scalarProof : KardashevListedCase.scalar.Statement := by
  intro p n lane rows hm wanted
  have go (xs : List (Nat × Bool)) (alive : Nat) (live : alive.testBit lane=true)
      (h : ∀ q ∈ xs, value p n lane q.1=q.2) :
      (surviveS p.all n p.gates p.output p.one p.complement p.mask xs alive).testBit lane=true := by
    induction xs generalizing alive with
    | nil => exact live
    | cons q xs ih =>
      obtain ⟨r,v⟩ := q
      have eq := h (r,v) (List.mem_cons_self ..)
      have next := agrees p n lane r hm
      change value p n lane r=v at eq;rw [eq] at next
      have bit : (alive &&& agreeS p.all n p.gates p.output p.one p.complement p.mask r v).testBit lane=true := by simp [Nat.testBit_and,live,next]
      change (Nat.land alive (agreeS p.all n p.gates p.output p.one p.complement p.mask r v)).testBit lane=true at bit
      unfold surviveS
      split
      · next h0 => rw [h0] at bit;simpa using bit
      · next k hk =>
          apply ih _ (hk ▸ bit)
          intro q mem;exact h q (List.mem_cons_of_mem _ mem)
  exact go rows p.all hm wanted
open Mod3 KardashevListedLanes
private theorem evalWith {α : Type} (v : Nat) (f : Nat → α) : withNat v f=f v := by cases v <;> rfl
private theorem overOffset {α β : Type} (fan W k acc pk : Nat) (f : Nat → Nat → α) (g : α → β) :
    g (offsetsK fan W k acc pk f)=offsetsK fan W k acc pk (fun a b => g (f a b)) := by
  induction k generalizing acc pk with
  | zero => rfl
  | succ k ih => simp only [offsetsK,evalWith,ih]
private theorem overSelect {α β : Type} (t all blk low off k e : Nat) (f : Nat → Nat → Nat → α) (g : α → β) :
    g (selK t all blk low off k e f)=selK t all blk low off k e (fun a b c => g (f a b c)) := by
  simp only [selK,evalWith]
private theorem overPrepare {α β : Type} (n t all blk low fan off i cnt : Nat) (gs : List Gate)
    (f : Nat → List SGate → α) (g : α → β) :
    g (prepareK n t all blk low fan off i cnt gs f)=prepareK n t all blk low fan off i cnt gs (fun a b => g (f a b)) := by
  induction gs generalizing i cnt f with
  | nil => rfl
  | cons gate gs ih =>
    simp only [prepareK,selK,evalWith]
    exact ih _ _ _
private def checked (n : Nat) (rows : List (Nat × Bool)) (p : Frame) :=
  decide (p.count < 2^32) &&
    (surviveS p.all n p.gates p.output p.one p.complement p.mask rows p.all == 0)

private theorem factor (n : Nat) (gs : List Gate) (out : Nat) (rows : List (Nat × Bool)) :
    tapFreeB n gs out rows = (wiredFrom n gs && decide (out < n+gs.length) && decide (gs.length ≤ 100) && checked n rows (frame n gs out)) := by
  simp only [tapFreeB,evalWith,frame]
  apply congrArg (fun v => wiredFrom n gs && decide (out < n+gs.length) && decide (gs.length ≤ 100) && v)
  rw [overOffset (fanoutsP out gs) (n+gs.length) (n+gs.length) 1 0 _ (checked n rows)]
  apply congrArg (offsetsK (fanoutsP out gs) (n+gs.length) (n+gs.length) 1 0)
  funext off t
  -- The budget guard is known before the prepared gates are traversed.
  let a := (1<<<(t*t))-1
  let b := (1<<<t)-1
  let low := lowBits t t
  let cnt := fanoutsP out gs
  let mk (nread : Nat) (sgs : List SGate) := selK t a b low ((off>>>(32*out)) &&& 0xFFFFFFFF) ((cnt>>>(8*out)) &&& 255) ((nread>>>(8*out)) &&& 255) (fun x y z => (⟨t,a,sgs,n+gs.length-1-out,x,y,z⟩ : Frame))
  change (decide (t<2^32) && prepareK n t a b low cnt off 0 0 gs _) = checked n rows (prepareK n t a b low cnt off 0 0 gs mk)
  rw [overPrepare n t a b low cnt off 0 0 gs mk (checked n rows)]
  have pre (f : Nat → List SGate → Bool) : (decide (t<2^32) && prepareK n t a b low cnt off 0 0 gs f) =
      prepareK n t a b low cnt off 0 0 gs (fun i gs => decide (t<2^32) && f i gs) :=
    overPrepare _ _ _ _ _ _ _ _ _ _ _ (fun v => decide (t<2^32) && v)
  rw [pre]
  apply congrArg (prepareK n t a b low cnt off 0 0 gs)
  funext ix gates
  dsimp only [mk]
  simp only [selK,evalWith,checked] <;> rfl

private theorem bitsMod (n k : Nat) : bits n (k%2^n)=bits n k := by
  unfold bits
  apply List.map_congr_left
  intro i hi
  simp [Nat.testBit_mod_two_pow,List.mem_range.mp hi]

theorem KardashevListedCase.link (packed : KardashevListedCase.pair.Statement) (scalar : KardashevListedCase.scalar.Statement) :
    Tap.tap_listed_sound.Statement := by
  intro n gs out f rows yes agree a ma b mb computes
  rw [factor] at yes
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
  obtain ⟨⟨⟨hw,ho⟩,limit⟩,count,empty⟩ := yes
  obtain ⟨lane,lit,interpret⟩ := packed n gs out hw ho limit count a ma b mb
  have wanted (q : Nat × Bool) (hq : q∈rows) : value (frame n gs out) n lane q.1=q.2 := by
    have eq := computes (q.1%2^n) (Nat.mod_lt _ (Nat.two_pow_pos n))
    rw [bitsMod] at eq
    exact (interpret _).trans (eq.trans (agree q hq))
  have final := scalar _ n lane rows lit wanted
  rw [empty] at final
  simp at final
open Mod3
namespace KardashevListedMasks

def Allowed (k e q : Nat) : Prop := q<2^k ∧ (e<k → q.testBit e=true)
private theorem hiBit (k r : Nat) (lt : r<2^k) : (2^k+r).testBit k=true := by
  simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt]

theorem allowed_succ (k e q : Nat) : Allowed (k+1) e q ↔
    (e≠k ∧ Allowed k e q) ∨ ∃ r, Allowed k e r ∧ q=2^k+r := by
  constructor
  · rintro ⟨sz,s⟩
    rw [Nat.pow_succ] at sz
    by_cases lt : q<2^k
    · left
      refine ⟨?_,lt,fun ek => s (by omega)⟩
      intro eq;subst e
      have := s (by omega : k<k+1)
      simp [Nat.testBit_lt_two_pow lt] at this
    · right;let r:=q-2^k
      have eq : q=2^k+r := by dsimp [r];omega
      refine ⟨r,⟨by dsimp [r];omega,?_⟩,eq⟩
      intro ek
      have h:=s (show e<k+1 by omega)
      rw [eq,Nat.testBit_two_pow_add_gt ek] at h;exact h
  · rintro (⟨ne,lt,h⟩ | ⟨r,⟨lt,h⟩,rfl⟩)
    · exact ⟨by rw [Nat.pow_succ];omega,fun ek => h (by omega)⟩
    · refine ⟨by rw [Nat.pow_succ];omega,?_⟩
      intro ek;by_cases eq : e=k
      · subst e;exact hiBit k r lt
      · have small : e<k := by omega
        rw [Nat.testBit_two_pow_add_gt small];exact h small

private theorem sh (x off p : Nat) : (x <<< off).testBit p =true ↔
    ∃ u, x.testBit u=true ∧ u+off=p := by
  change (x <<< off).testBit p=true ↔ _
  rw [Nat.testBit_shiftLeft]
  by_cases h : off≤p
  · simp [h]
    constructor
    · intro hit;exact ⟨p-off,hit,by omega⟩
    · rintro ⟨u,hit,eq⟩
      have : p-off=u := by omega
      rwa [this]
  · simp [h]
    intro i _;omega

theorem lowBits_iff (t k p : Nat) : (lowBits t k).testBit p=true ↔ ∃ i, i<k ∧ p=i*t := by
  induction k with
  | zero => simp [lowBits]
  | succ k ih =>
    change ((lowBits t k)|||(1<<<(k*t))).testBit p=true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨i,lt,e⟩ | e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨k,by omega,by omega⟩
    · rintro ⟨i,lt,e⟩
      by_cases low : i<k
      · exact Or.inl ⟨i,low,e⟩
      · right;have eq : i=k := by omega
        subst i;exact e.symm

private theorem patWith {α : Type} (x : Nat) (f : Nat → α) : withNat x f=f x := by cases x <;> rfl
theorem pat_iff (x w e k p : Nat) : (pat x w e k).testBit p=true ↔
    ∃ q v, Allowed k e q ∧ x.testBit v=true ∧ v+q*3*w=p := by
  induction k generalizing p with
  | zero =>
    simp only [pat]
    constructor
    · intro h;exact ⟨0,p,⟨by decide,by omega⟩,h,by simp⟩
    · rintro ⟨q,v,⟨lim,_⟩,hit,eq⟩
      have z : q=0 := by simpa using lim
      subst q;simp at eq;simpa [eq] using hit
  | succ k ih =>
    let delta := (2^k)*3*w
    have shifted : ((pat x w e k) <<< delta).testBit p=true ↔
        ∃ r v, Allowed k e r ∧ x.testBit v=true ∧ v+(2^k+r)*3*w=p := by
      rw [sh]
      constructor
      · rintro ⟨u,hit,eq⟩
        obtain ⟨r,v,ok,bit,base⟩ := (ih u).mp hit
        refine ⟨r,v,ok,bit,?_⟩
        simp only [Nat.add_mul]
        dsimp [delta] at eq;omega
      · rintro ⟨r,v,ok,bit,eq⟩
        refine ⟨v+r*3*w,(ih _).mpr ⟨r,v,ok,bit,rfl⟩,?_⟩
        simp only [Nat.add_mul] at eq;dsimp [delta];omega
    simp only [pat,patWith]
    change (if k=e then (pat x w e k <<< delta) else (pat x w e k ||| (pat x w e k <<< delta))).testBit p=true ↔ _
    by_cases eq : k=e
    · subst e;simp only [ite_true,shifted]
      constructor
      · rintro ⟨r,v,valid,bit,pos⟩;exact ⟨_,v,(allowed_succ ..).mpr (Or.inr ⟨r,valid,rfl⟩),bit,pos⟩
      · rintro ⟨q,v,valid,bit,pos⟩
        rcases (allowed_succ ..).mp valid with ⟨ne,_⟩ | ⟨r,ok,rfl⟩
        · contradiction
        · exact ⟨r,v,ok,bit,pos⟩
    · simp only [if_neg eq,Nat.testBit_or,Bool.or_eq_true,ih,shifted]
      constructor
      · rintro (⟨q,v,ok,bit,pos⟩ | ⟨r,v,ok,bit,pos⟩)
        · exact ⟨q,v,(allowed_succ ..).mpr (Or.inl ⟨Ne.symm eq,ok⟩),bit,pos⟩
        · exact ⟨_,v,(allowed_succ ..).mpr (Or.inr ⟨r,ok,rfl⟩),bit,pos⟩
      · rintro ⟨q,v,valid,bit,pos⟩
        rcases (allowed_succ ..).mp valid with ⟨_,ok⟩ | ⟨r,ok,rfl⟩
        · exact Or.inl ⟨q,v,ok,bit,pos⟩
        · exact Or.inr ⟨r,v,ok,bit,pos⟩
end KardashevListedMasks
namespace KardashevListedMasks

def Used (k e q : Nat) := Allowed k (k-1-e) q
private theorem positiveUsed {k e q : Nat} (eBound : e<k) (a : Used k e q) : 0<q := by
  by_cases z : q=0
  · have bit := a.2 (show k-1-e<k by omega)
    simp [z] at bit
  · omega

def classAt (off k e c i : Nat) : Prop := ∃ q, Used k e q ∧ i+3=off+c+q*3

private theorem digitsUnique (t i j u v : Nat) (hj : j<t) (hv : v<t)
    (h : i*t+j=u*t+v) : i=u ∧ j=v := by
  have ht : t>0 := by omega
  rw [Nat.mul_comm i t,Nat.mul_comm u t] at h
  constructor
  · simpa only [Nat.mul_add_div ht,Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hv,Nat.add_zero] using congrArg (fun x=>x/t) h
  · simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hv] using congrArg (fun x=>x%t) h

def selectorA (t off k e c : Nat) :=
  ((((pat ((1<<<t)-1) t (k-1-e) k) >>> (3*t)) <<< (off*t)) <<< (c*t))

theorem selectorA_iff (t off k e c i j : Nat) (hj : j<t) (he : e<k) :
    (selectorA t off k e c).testBit (i*t+j)=true ↔ classAt off k e c i := by
  unfold selectorA
  constructor
  · intro h
    obtain ⟨u,h0,et⟩ := (sh ..).mp h
    obtain ⟨v,h1,eo⟩ := (sh ..).mp h0
    rw [Nat.testBit_shiftRight] at h1
    obtain ⟨q,b,used,blk,en⟩ := (pat_iff ..).mp h1
    have hb : b<t := by simpa [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] using blk
    have combo : (i+3)*t+j=(off+c+q*3)*t+b := by simp only [Nat.add_mul];omega
    exact ⟨q,used,(digitsUnique _ _ _ _ _ hj hb combo).1⟩
  · rintro ⟨q,used,eq⟩
    have pos:=positiveUsed he used
    let d:=q*3-3
    have rest : i=d+off+c := by dsimp [d];omega
    have q3 : q*3=d+3 := by dsimp [d];omega
    apply (sh ..).mpr
    refine ⟨(d+off)*t+j,?_,by rw [rest];simp [Nat.add_mul];omega⟩
    apply (sh ..).mpr
    refine ⟨d*t+j,?_,by simp [Nat.add_mul];omega⟩
    rw [Nat.testBit_shiftRight]
    exact (pat_iff ..).mpr ⟨q,j,used,by simpa [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] using hj,by rw [q3];simp only [Nat.add_mul];omega⟩

def selectorB (t off k e c : Nat) :=
  ((((pat (lowBits t t) 1 (k-1-e) k) >>> 3) <<< off) <<< c)

theorem selectorB_iff (t off k e c i j : Nat) (hi : i<t) (hj : j<t) (he : e<k) (hc : c<3)
    (fits : off+3*(2^k-1)≤t) :
    (selectorB t off k e c).testBit (i*t+j)=true ↔ classAt off k e c j := by
  unfold selectorB;constructor
  · intro h
    obtain ⟨u,h0,et⟩ := (sh ..).mp h
    obtain ⟨v,h1,eo⟩ := (sh ..).mp h0
    rw [Nat.testBit_shiftRight] at h1
    obtain ⟨q,b,used,low,en⟩ := (pat_iff ..).mp h1
    obtain ⟨row,rowBound,rfl⟩ := (lowBits_iff ..).mp low
    have qBound := used.1
    have pos:=positiveUsed he used
    let d:=off+c+q*3-3
    have eq : off+c+q*3=d+3 := by dsimp [d];omega
    have small : d<t := by dsimp [d];omega
    simp only [Nat.mul_one] at en
    have combo : i*t+j=row*t+d := by omega
    have jEq := (digitsUnique t i j row d hj small combo).2
    exact ⟨q,used,by omega⟩
  · rintro ⟨q,used,eq⟩
    have pos:=positiveUsed he used
    let d:=q*3-3
    have rest : j=d+off+c := by dsimp [d];omega
    have q3 : q*3=d+3 := by dsimp [d];omega
    apply (sh ..).mpr
    refine ⟨i*t+d+off,?_,by omega⟩
    apply (sh ..).mpr
    refine ⟨i*t+d,?_,by omega⟩
    rw [Nat.testBit_shiftRight]
    exact (pat_iff ..).mpr ⟨q,i*t,used,(lowBits_iff ..).mpr ⟨i,hi,rfl⟩,by simp [q3];omega⟩
end KardashevListedMasks
namespace KardashevListedMasks
private def bclass (off k e c i : Nat) : Bool :=
  let val:=i-(off+c)
  let q:=val/3+1
  decide (off+c≤i) && (val%3==0) && decide (q<2^k) && q.testBit (k-1-e)
private theorem bclass_spec (off k e c i : Nat) (he : e<k) : bclass off k e c i=true ↔ classAt off k e c i := by
  simp only [bclass,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨le,mod⟩,limit⟩,bit⟩
    exact ⟨_,⟨limit,fun _ => bit⟩,by omega⟩
  · rintro ⟨q,used,eq⟩
    have pos:=positiveUsed he used
    have id : (i-(off+c))/3+1=q := by omega
    refine ⟨⟨⟨by omega,by omega⟩,id ▸ used.1⟩,?_⟩
    rw [id];exact used.2 (by omega)

private theorem boolEq (x y : Bool) : (x=true ↔ y=true) → x=y := by cases x <;> cases y <;> simp

private def policy (a0 a1 a2 b0 b1 b2 v : Bool) : Bool :=
  let ignored := !(a0 || a1 || a2)
  let one := a1 || (ignored && b1)
  let comp := a2 || (ignored && b2)
  let mask := comp ^^ (ignored && !(b0 || b1 || b2))
  one || (comp ^^ (v && mask))

private theorem tagPolicy (first second : Option (Fin 3)) (v : Bool) :
    policy (decide (first=some 0)) (decide (first=some 1)) (decide (first=some 2))
      (decide (second=some 0)) (decide (second=some 1)) (decide (second=some 2)) v =
    (match first.orElse (fun _ => second) with
    | none => v
    | some c => if c=0 then false else if c=1 then true else !v) := by
  have cases3 (a : Option (Fin 3)) : a=none ∨ a=some 0 ∨ a=some 1 ∨ a=some 2 := by
    cases a with
    | none => simp
    | some c =>
      have : c=0 ∨ c=1 ∨ c=2 := by
        have : c.val=0 ∨ c.val=1 ∨ c.val=2 := by omega
        rcases this with l | l | l
        · exact Or.inl (Fin.ext l)
        · exact Or.inr (Or.inl (Fin.ext l))
        · exact Or.inr (Or.inr (Fin.ext l))
      simp_all
  rcases cases3 first with rfl|rfl|rfl|rfl <;> rcases cases3 second with rfl|rfl|rfl|rfl <;> cases v <;> decide

theorem selection (t off k e i j : Nat) (hi : i<t) (hj : j<t) (he : e<k) (fits : off+3*(2^k-1)≤t)
    (first second : Option (Fin 3)) (v : Bool)
    (fa : ∀ c : Fin 3, classAt off k e c.val i ↔ first=some c)
    (fb : ∀ c : Fin 3, classAt off k e c.val j ↔ second=some c) :
    selK t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) off k e
        (fun one inv mask => one.testBit (i*t+j) || (inv.testBit (i*t+j) ^^ (v && mask.testBit (i*t+j)))) =
      (match first.orElse (fun _ => second) with
       | none => v
       | some c => if c=0 then false else if c=1 then true else !v) := by
  let lane:=i*t+j
  let all:=(1<<<(t*t))-1
  let A:=((pat ((1<<<t)-1) t (k-1-e) k) >>> (3*t)) <<< (off*t)
  let B:=((pat (lowBits t t) 1 (k-1-e) k) >>> 3) <<< off
  have bitA (c : Fin 3) : (A <<< (c.val*t)).testBit lane = decide (first=some c) := by
    apply boolEq
    simpa only [decide_eq_true_eq,selectorA,A,lane] using (selectorA_iff t off k e c i j hj he).trans (fa c)
  have bitB (c : Fin 3) : (B <<< c.val).testBit lane = decide (second=some c) := by
    apply boolEq
    simpa only [decide_eq_true_eq,selectorB,B,lane] using (selectorB_iff t off k e c i j hi hj he c.isLt fits).trans (fb c)
  have a0 : A.testBit lane=decide (first=some 0) := by simpa using bitA 0
  have a1 : (A<<<t).testBit lane=decide (first=some 1) := by simpa using bitA 1
  have a2 : (A<<<(2*t)).testBit lane=decide (first=some 2) := bitA 2
  have b0 : B.testBit lane=decide (second=some 0) := by simpa using bitB 0
  have b1 : (B<<<1).testBit lane=decide (second=some 1) := bitB 1
  have b2 : (B<<<2).testBit lane=decide (second=some 2) := bitB 2
  have lim : lane<t*t := by
    have le := Nat.mul_le_mul_right t (show i+1≤t by omega)
    rw [Nat.add_mul] at le;dsimp [lane];simp at le;omega
  have full : all.testBit lane=true := by simp [all,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,lim]
  let an:=all ^^^ (A ||| (A<<<t) ||| (A<<<(2*t)))
  let one:=(A<<<t) ||| (an &&& (B<<<1))
  let inv:=(A<<<(2*t)) ||| (an &&& (B<<<2))
  let mask:=inv ^^^ (an &&& (all ^^^ (B ||| (B<<<1) ||| (B<<<2))))
  simp only [selK,patWith]
  change (one.testBit lane || (inv.testBit lane ^^ (v && mask.testBit lane)))=_
  rw [← tagPolicy first second v]
  simp only [one,inv,mask,an,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,a0,a1,a2,b0,b1,b2,full,policy,Bool.true_xor]
end KardashevListedMasks
namespace KardashevListedMasks
open Mod3
def code (m : Nat) : List Nat → Nat
  | [] => 0
  | p::ps => if m.testBit p then 2^ps.length+code m ps else code m ps
theorem codeBound (m : Nat) (ps : List Nat) : code m ps<2^ps.length := by
  induction ps with
  | nil => simp [code]
  | cons p ps ih => simp only [code,List.length_cons,Nat.pow_succ];split <;> omega
theorem codeAt (m : Nat) (ps : List Nat) (e p : Nat) (loc : ps[e]?=some p) :
    (code m ps).testBit (ps.length-1-e)=m.testBit p := by
  induction ps generalizing e with
  | nil => simp at loc
  | cons a ps ih =>
    cases e with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at loc;subst p
      simp only [List.length_cons,Nat.add_one_sub_one,Nat.sub_zero,code]
      cases bit : m.testBit a
      · simp [Nat.testBit_lt_two_pow (codeBound m ps)]
      · simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (codeBound m ps)]
    | succ e =>
      simp only [List.getElem?_cons_succ] at loc
      have size : e<ps.length := List.getElem?_eq_some_iff.mp loc |>.choose
      have id : (a::ps).length-1-(e+1)=ps.length-1-e := by simp;omega
      rw [id];simp only [code]
      cases bit : m.testBit a <;> simp [Nat.testBit_two_pow_add_gt (show ps.length-1-e<ps.length by omega),ih e loc]

private theorem support (ps : List Nat) (m : Nat) (mem : m∈subsets ps) (i : Nat) (bit : m.testBit i=true) :
    i∈ps := by
  induction ps generalizing m with
  | nil => simp [subsets] at mem;subst m;simp at bit
  | cons p ps ih =>
    rw [subsets,List.mem_append] at mem
    rcases mem with prior | added
    · exact List.mem_cons_of_mem _ (ih m prior bit)
    · obtain ⟨m,h,rfl⟩:=List.mem_map.mp added
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      rcases bit with prior | eq
      · exact List.mem_cons_of_mem _ (ih m h prior)
      · exact List.mem_cons.mpr (Or.inl eq.symm)

theorem codePositive (m : Nat) (ps : List Nat) (mem : m∈subsets ps) (ne : m≠0) : 0<code m ps := by
  by_cases z : code m ps=0
  · exfalso;apply ne;apply Nat.eq_of_testBit_eq
    intro i
    by_cases b : m.testBit i=true
    · obtain ⟨e,he,rfl⟩:=List.mem_iff_getElem.mp (support ps m mem i b)
      have eq := codeAt m ps e ps[e] (by simp [he])
      simp [z,b] at eq
    · simp [Bool.eq_false_iff.mpr b]
  · omega

def start (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | s+1 => start f s + 3*(2^(f s)-1)
theorem startMono (f : Nat → Nat) {x y : Nat} (h : x≤y) : start f x≤start f y := by
  induction y with
  | zero =>
    have eq : x=0 := by omega
    simp [eq]
  | succ y ih =>
    by_cases eq : x=y+1
    · subst x;omega
    · have p:=ih (show x≤y by omega)
      simp [start];omega
theorem startPos (f : Nat → Nat) (s : Nat) : 0<start f s := by
  have h:=startMono f (Nat.zero_le s);change 1≤start f s at h;omega

def tag (t : Mod3.Tap) (p s : Nat) : Option (Fin 3) :=
  if t.wire=s ∧ t.places.testBit p=true then some (if t.sub=0 then 0 else if t.sub=1 then 1 else 2) else none
private theorem classBounds {f : Nat → Nat} {s e i : Nat} (c : Fin 3) (he : e<f s) (h : classAt (start f s) (f s) e c i) :
    start f s≤i ∧ i<start f (s+1) := by
  obtain ⟨q,ok,eq⟩:=h;have pos:=positiveUsed he ok;have upper:=ok.1;have cBound:=c.isLt
  simp only [start];omega

theorem positionOfTap (gs : List Gate) (out W : Nat) (tap : Mod3.Tap) (present : tap∈tapsOf gs out W) :
    let f := fun s => (placesOf gs out s).length
    ∃ idx, idx < start f W ∧ ∀ s, s<W → ∀ e p, (placesOf gs out s)[e]?=some p →
      ∀ c : Fin 3, classAt (start f s) (f s) e c idx ↔ tag tap p s=some c := by
  let f := fun s => (placesOf gs out s).length
  change ∃ idx, idx < start f W ∧ _ 
  rcases List.mem_cons.mp present with empty | someWire
  · subst tap
    refine ⟨0,startPos f W,?_⟩
    intro s hs e p mem c
    change classAt (start f s) (f s) e c 0 ↔ tag ⟨0,0,0⟩ p s=some c
    have he : e<f s := List.getElem?_eq_some_iff.mp mem |>.choose
    have no : ¬classAt (start f s) (f s) e c 0 := by
      intro h;have b:=(classBounds c he h).1;have := startPos f s;omega
    simp [no,tag]
  · obtain ⟨wire,range,tapIn⟩:=List.mem_flatMap.mp someWire
    have wBound:=List.mem_range.mp range
    obtain ⟨m,ad,tapCase⟩:=List.mem_flatMap.mp tapIn
    obtain ⟨sub,ne⟩:=List.mem_filter.mp ad
    have nonzero : m≠0 := by simpa using ne
    have info : tap.wire=wire ∧ tap.places=m ∧ tap.sub<3 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at tapCase
      rcases tapCase with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by dsimp;omega⟩
    obtain ⟨sw,mEq,sc⟩:=info
    let cls : Fin 3 := ⟨tap.sub,sc⟩
    let q:=code m (placesOf gs out wire)
    have positive : 0<q := codePositive m _ sub nonzero
    have bound : q<2^(f wire) := codeBound m _
    let idx:=start f wire+(q-1)*3+cls.val
    have own : start f wire≤idx ∧ idx<start f (wire+1) := by
      dsimp only [idx];rw [start];have := cls.isLt;omega
    refine ⟨idx,Nat.lt_of_lt_of_le own.2 (startMono f (show wire+1≤W by omega)),?_⟩
    intro s hs e p mem c
    change classAt (start f s) (f s) e c idx ↔ tag tap p s=some c
    have he : e<f s := List.getElem?_eq_some_iff.mp mem |>.choose
    by_cases same : wire=s
    · subst s
      have atP : q.testBit (f wire-1-e) = m.testBit p := codeAt m _ e p mem
      have tagCode : (if tap.sub=0 then (0:Fin 3) else if tap.sub=1 then 1 else 2)=cls := by
        apply Fin.ext
        by_cases z : tap.sub=0 <;> by_cases o : tap.sub=1 <;> simp [z,o,cls] <;> omega
      simp only [tag,sw,mEq,true_and,tagCode]
      constructor
      · rintro ⟨q',match_,pos⟩
        have cB:=c.isLt;have clB:=cls.isLt
        have en : q'=q ∧ c.val=cls.val := by dsimp only [idx] at pos;omega
        have bit:=match_.2 (show f wire-1-e < f wire by omega)
        rw [en.1,atP] at bit
        simp [bit,Fin.ext en.2]
      · intro hit
        by_cases bit : m.testBit p=true
        · have eq : cls=c := by simpa [bit] using hit
          subst c
          exact ⟨q,⟨bound,fun _ => atP.trans bit⟩,by dsimp [idx];omega⟩
        · simp [bit] at hit
    · have no : ¬classAt (start f s) (f s) e c idx := by
        intro cl
        have extents:=classBounds c he cl
        rcases Nat.lt_or_gt_of_ne same with less | greater
        · have := startMono f (show wire+1≤s by omega);omega
        · have := startMono f (show s+1≤wire by omega);omega
      simp [no,tag,sw,same]
end KardashevListedMasks
namespace KardashevListedMasks
open Mod3
def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | W+1,f => f 0 + base * pack base W (fun j => f (j+1))
theorem packAdd (base W : Nat) (f g : Nat → Nat) :
    pack base W (fun i=>f i+g i)=pack base W f+pack base W g := by
  induction W generalizing f g with
  | zero => rfl
  | succ W ih =>
    simp only [pack,ih (fun j=>f (j+1)) (fun j=>g (j+1)),Nat.mul_add]
    omega
theorem packZero (base W : Nat) : pack base W (fun _=>0)=0 := by
  induction W with | zero => rfl | succ W ih => simp [pack,ih]
private theorem packCong (base W : Nat) (f g : Nat → Nat) (eq : ∀ i, i<W → f i=g i) :
    pack base W f=pack base W g := by
  induction W generalizing f g with
  | zero => rfl
  | succ W ih =>
    simp only [pack,eq 0 (by omega)]
    rw [ih (fun j=>f (j+1)) (fun j=>g (j+1)) (fun j hj=>eq (j+1) (by omega))]
def tick (w s : Nat) : Nat := if w=s then 1 else 0
theorem packTick (base W k : Nat) (bound : k<W) : pack base W (tick k)=base^k := by
  induction W generalizing k with
  | zero => omega
  | succ W ih =>
    cases k with
    | zero =>
      simp only [pack,tick,ite_true,Nat.pow_zero]
      have eq : (fun j : Nat => if 0=j+1 then 1 else 0)=(fun _=>0) := by funext j;simp
      rw [eq,packZero];simp
    | succ k =>
      change tick (k+1) 0 + base * pack base W (fun j=>tick (k+1) (j+1))=_
      have e : (fun j=>tick (k+1) (j+1))=tick k := by funext j;simp [tick]
      rw [e,ih k (by omega)]
      simp [tick,Nat.pow_succ,Nat.mul_comm]

theorem packDigit (base W s : Nat) (f : Nat → Nat) (small : ∀ j, j<W → f j<base)
    (inBounds : s<W) : pack base W f / base^s % base=f s := by
  induction W generalizing s f with
  | zero => omega
  | succ W ih =>
    have first:=small 0 (by omega)
    cases s with
    | zero => simp [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt first]
    | succ s =>
      have div : (f 0+base*pack base W (fun j=>f (j+1)))/base=pack base W (fun j=>f (j+1)) := by
        simp [Nat.add_mul_div_left _ _ (show 0<base by omega),Nat.div_eq_of_lt first]
      rw [pack,Nat.pow_succ,Nat.mul_comm (base^s) base,← Nat.div_div_eq_div_mul,div]
      exact ih s _ (fun j h=>small (j+1) (by omega)) (by omega)

private theorem field8 (W s : Nat) (f : Nat→Nat) (small : ∀ j,j<W → f j<256) (bound : s<W) :
    ((pack 256 W f >>> (8*s)) &&& 255)=f s := by
  change ((pack 256 W f >>> (8*s)) &&& (2^8-1))=f s
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact packDigit 256 W s f small bound
private theorem field32 (W s : Nat) (f : Nat→Nat) (small : ∀ j,j<W → f j<2^32) (bound : s<W) :
    ((pack (2^32) W f >>> (32*s)) &&& 0xffffffff)=f s := by
  change ((pack (2^32) W f >>> (32*s)) &&& (2^32-1))=f s
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact packDigit _ W s f small bound
private theorem increment (W s : Nat) (f : Nat→Nat) (bound : s<W) :
    pack 256 W f+(1<<<(8*s))=pack 256 W (fun j=>f j+tick s j) := by
  rw [packAdd,packTick _ _ _ bound,Nat.one_shiftLeft,Nat.pow_mul]

def degree (s : Nat) : List Gate → Nat
  | [] => 0
  | g::gs => tick g.a s+tick g.b s+degree s gs
theorem degrees (s i : Nat) (gs : List Gate) : (placesFrom i gs s).length=degree s gs := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    by_cases a : g.a=s <;> by_cases b : g.b=s <;> simp [placesFrom,degree,tick,a,b,ih] <;> omega
theorem fanEq (gs : List Gate) (out s : Nat) : (placesOf gs out s).length=degree s gs+tick out s := by
  by_cases h : out=s <;> simp [placesOf,tick,h,degrees]
theorem degreeBound (gs : List Gate) (s : Nat) : degree s gs≤2*gs.length := by
  induction gs with
  | nil => simp [degree]
  | cons g gs ih =>
    simp only [degree,List.length_cons]
    by_cases a : g.a=s <;> by_cases b : g.b=s <;> simp [tick,a,b] <;> omega
theorem fanSmall (gs : List Gate) (out s : Nat) (size : gs.length≤100) : (placesOf gs out s).length<256 := by
  rw [fanEq];have := degreeBound gs s
  by_cases eq : out=s <;> simp [tick,eq] <;> omega
theorem fanPacked (W i out : Nat) (gs : List Gate) (ho : out<W) (lim : i+gs.length≤W) (hw : wiredFrom i gs=true) :
    fanoutsP out gs=pack 256 W (fun s=>degree s gs+tick out s) := by
  induction gs generalizing i with
  | nil =>
    have eq : (fun s=>degree s []+tick out s)=tick out := by funext s;simp [degree]
    rw [eq,packTick _ _ _ ho];change 1<<<(8*out)=256^out
    rw [Nat.one_shiftLeft,Nat.pow_mul]
  | cons g gs ih =>
    simp [wiredFrom] at hw;simp only [List.length_cons] at lim
    have ca : g.a<W := by omega
    have cb : g.b<W := by omega
    have eq : (fun s=>degree s (g::gs)+tick out s)=(fun s=>(tick g.a s+tick g.b s)+(degree s gs+tick out s)) := by funext s;simp [degree,Nat.add_assoc]
    change (1<<<(8*g.a))+(1<<<(8*g.b))+fanoutsP out gs=_
    rw [eq,packAdd,packAdd,packTick _ _ _ ca,packTick _ _ _ cb,ih (i+1) (by omega) hw.2]
    simp only [Nat.one_shiftLeft,Nat.pow_mul]
end KardashevListedMasks
namespace KardashevListedMasks
open Mod3
private theorem snoc (B W : Nat) (f : Nat→Nat) :
    pack B (W+1) f=pack B W f+f W*B^W := by
  induction W generalizing f with
  | zero => simp [pack]
  | succ W ih =>
    change f 0+B*pack B (W+1) (fun s=>f (s+1))=(f 0+B*pack B W (fun s=>f (s+1)))+f (W+1)*B^(W+1)
    rw [ih,Nat.mul_add,Nat.pow_succ];ac_rfl
private theorem packBound (B W : Nat) (f : Nat→Nat) (small : ∀ s, s<W → f s<B) : pack B W f<B^W := by
  induction W generalizing f with
  | zero => simp [pack]
  | succ W ih =>
    have head:=small 0 (show 0<W+1 by omega)
    have tail:=ih (fun s=>f (s+1)) (fun j h=>small (j+1) (by omega))
    have bound := Nat.mul_le_mul_left B (show pack B W (fun s=>f (s+1))+1≤B^W by omega)
    rw [Nat.mul_add,Nat.mul_one] at bound
    change f 0+B*pack B W (fun s=>f (s+1)) < B^(W+1)
    rw [Nat.pow_succ,Nat.mul_comm (B^W) B];omega

def offWord (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => offWord f i ||| ((start f i) <<< (32*i))
private theorem offPacked (f : Nat → Nat) (W : Nat) (small : ∀ i, i<W → start f i<2^32) :
    offWord f W=pack (2^32) W (start f) := by
  induction W with
  | zero => rfl
  | succ W ih =>
    have olds (i : Nat) (h : i<W) := small i (by omega)
    have lower := packBound (2^32) W (start f) olds
    have asPow : (2^(32*W):Nat)=(2^32)^W := Nat.pow_mul _ _ _
    change (_ ||| (_ <<< _))=_
    rw [ih olds,snoc,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (asPow ▸ lower)]
    simp [Nat.shiftLeft_eq,Nat.pow_mul,Nat.add_comm]

private theorem offWith {α : Type} (v : Nat) (f : Nat → α) : withNat v f=f v := by cases v <;> rfl
theorem offsets_eval {α : Type} (fan W : Nat) (f : Nat→Nat)
    (fanAt : ∀ s, s<W → (fan >>> (8*s) &&& 255)=f s) (i k : Nat) (end_ : i+k=W) (kont : Nat→Nat→α) :
    offsetsK fan W k (start f i) (offWord f i) kont=kont (offWord f W) (start f W) := by
  induction k generalizing i with
  | zero => simp at end_;subst i;rfl
  | succ k ih =>
    have ix : Nat.sub W (Nat.succ k)=i := by change W-(k+1)=i; omega
    have read : (Nat.land (Nat.shiftRight fan (Nat.mul 8 i)) 255)=f i := fanAt i (by omega)
    simp only [offsetsK,offWith,ix,read]
    exact ih (i+1) (by omega)

def prepared (n t all blk low fan offsets : Nat) (gs : List Gate) : Nat × List SGate :=
  prepareK n t all blk low fan offsets 0 0 gs Prod.mk
def sel (t all blk low off k e : Nat) : Nat × Nat × Nat :=
  selK t all blk low off k e (fun a b c=>(a,b,c))
theorem selectCall {α : Type} (t all blk low off k e : Nat) (g : Nat→Nat→Nat→α) :
    selK t all blk low off k e g = let s:=sel t all blk low off k e;g s.1 s.2.1 s.2.2 := by
  simp only [sel,selK,offWith]

private theorem offMapSel {α β : Type} (t all blk low off k e : Nat) (f : Nat → Nat → Nat → α) (g : α → β) :
    g (selK t all blk low off k e f)=selK t all blk low off k e (fun a b c => g (f a b c)) := by
  simp only [selK,offWith]
private theorem offMapPrep {α β : Type} (n t all blk low fan off i cnt : Nat) (gs : List Gate)
    (f : Nat → List SGate → α) (g : α → β) :
    g (prepareK n t all blk low fan off i cnt gs f)=prepareK n t all blk low fan off i cnt gs (fun a b => g (f a b)) := by
  induction gs generalizing i cnt f with
  | nil => rfl
  | cons gate gs ih =>
    simp only [prepareK,selK,offWith]
    exact ih _ _ _
private theorem prepCall {α : Type} (n t all blk low fan offsets i cnt : Nat) (gs : List Gate)
    (g : Nat→List SGate→α) : prepareK n t all blk low fan offsets i cnt gs g =
    let z:=prepareK n t all blk low fan offsets i cnt gs Prod.mk;g z.1 z.2 := by
  exact (offMapPrep n t all blk low fan offsets i cnt gs Prod.mk (fun z => g z.1 z.2)).symm

def direct (n : Nat) (gs : List Gate) (out : Nat) (fan off t : Nat) : KardashevListedLanes.Frame :=
  let all := (1<<<(t*t))-1
  let blk := (1<<<t)-1
  let low := lowBits t t
  let prep := prepared n t all blk low fan off gs
  let pick := sel t all blk low ((off>>>(32*out)) &&& 0xffffffff) ((fan>>>(8*out)) &&& 255) ((prep.1>>>(8*out)) &&& 255)
  ⟨t,all,prep.2,n+gs.length-1-out,pick.1,pick.2.1,pick.2.2⟩

theorem frame_data (n : Nat) (gs : List Gate) (out : Nat) (hw : wiredFrom n gs=true)
    (ho : out<n+gs.length) (size : gs.length≤100) :
    let W:=n+gs.length
    let f:=fun s=>(placesOf gs out s).length
    KardashevListedLanes.frame n gs out=direct n gs out (fanoutsP out gs) (offWord f W) (start f W) := by
  let W:=n+gs.length
  let f:=fun s=>(placesOf gs out s).length
  have fields (s : Nat) (hs : s<W) : ((fanoutsP out gs >>> (8*s)) &&& 255)=f s := by
    have eq : fanoutsP out gs=pack 256 W f := by
      rw [fanPacked W n out gs ho (by omega) hw];apply packCong;intro j _;exact (fanEq gs out j).symm
    rw [eq];exact field8 W s f (fun j _ => fanSmall gs out j size) hs
  unfold KardashevListedLanes.frame
  let fan:=fanoutsP out gs
  let build (off t : Nat) := prepareK n t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) fan off 0 0 gs (fun cnt steps =>
    selK t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) ((off>>>(32*out)) &&& 0xffffffff) ((fan>>>(8*out)) &&& 255) ((cnt>>>(8*out)) &&& 255)
      (fun o c m=>(⟨t,(1<<<(t*t))-1,steps,W-1-out,o,c,m⟩ : KardashevListedLanes.Frame)))
  change offsetsK fan W W (start f 0) (offWord f 0) build=_
  rw [offsets_eval fan W f fields 0 W (by omega)]
  dsimp only [build,direct,prepared]
  rw [prepCall _ _ _ _ _ _ _ _ _ _ (fun _ _ => selK _ _ _ _ _ _ _ _)]
  rw [selectCall]

end KardashevListedMasks
namespace KardashevListedMasks
open Mod3

def visit (cnt s : Nat) := cnt+(1<<<(8*s))
def getPort (t all blk low fan off cnt s : Nat) :=
  sel t all blk low ((off>>>(32*s)) &&& 0xffffffff) ((fan>>>(8*s)) &&& 255) ((cnt>>>(8*s)) &&& 255)
def mkStage (n i all : Nat) (g : Gate) (pa pb : Nat × Nat × Nat) : SGate :=
  let m0:=bitAll all g.op 0
  let x01:=m0 ^^^ bitAll all g.op 1
  ⟨n+i-1-g.a,n+i-1-g.b,pa.1,pa.2.1,pa.2.2,pb.1,pb.2.1,pb.2.2,m0,x01,m0 ^^^ bitAll all g.op 2,(x01 ^^^ bitAll all g.op 2) ^^^ bitAll all g.op 3⟩

def compile (n t all blk low fan off : Nat) : Nat → Nat → List Gate → Nat × List SGate
  | _,cnt,[] => (cnt,[])
  | i,cnt,g::gs =>
    let pa:=getPort t all blk low fan off cnt g.a
    let cnt1:=visit cnt g.a
    let pb:=getPort t all blk low fan off cnt1 g.b
    let rest:=compile n t all blk low fan off (i+1) (visit cnt1 g.b) gs
    (rest.1,mkStage n i all g pa pb :: rest.2)
theorem compile_spec {α : Type} (n t all blk low fan off i cnt : Nat) (gs : List Gate) (kont : Nat→List SGate→α) :
    prepareK n t all blk low fan off i cnt gs kont =
    let pair:=compile n t all blk low fan off i cnt gs;kont pair.1 pair.2 := by
  induction gs generalizing i cnt kont with
  | nil => rfl
  | cons g gs ih =>
    simp only [prepareK,offWith,selectCall,compile,visit,getPort,mkStage,ih]
    rfl

private theorem degreeAppend (s : Nat) (as bs : List Gate) : degree s (as++bs)=degree s as+degree s bs := by
  induction as with
  | nil => simp [degree]
  | cons g as ih => simp [degree,ih,Nat.add_assoc]
private theorem placesAppend (i s : Nat) (as bs : List Gate) :
    placesFrom i (as++bs) s=placesFrom i as s ++ placesFrom (i+as.length) bs s := by
  induction as generalizing i with
  | nil => simp [placesFrom]
  | cons g as ih =>
    simp only [List.cons_append,placesFrom,ih,List.length_cons,List.append_assoc]
    rw [show i+1+as.length=i+(as.length+1) by omega]

theorem leftOccurrence (pre tail : List Gate) (g : Gate) (out : Nat) :
    (placesOf (pre++g::tail) out g.a)[degree g.a pre]?=some (2*pre.length) := by
  unfold placesOf
  rw [placesAppend,List.append_assoc,←degrees g.a 0 pre]
  simp [placesFrom, List.getElem?_append]
theorem rightOccurrence (pre tail : List Gate) (g : Gate) (out : Nat) :
    (placesOf (pre++g::tail) out g.b)[degree g.b pre+tick g.a g.b]?=some (2*pre.length+1) := by
  unfold placesOf
  rw [placesAppend,List.append_assoc,←degrees g.b 0 pre]
  by_cases eq : g.a=g.b <;> simp [placesFrom,tick,eq,List.getElem?_append]
theorem outputOccurrence (gs : List Gate) (out : Nat) :
    (placesOf gs out out)[degree out gs]?=some (2*gs.length) := by
  simp [placesOf,←degrees out 0 gs,List.getElem?_append]

private theorem fullBit (t i j : Nat) (hi : i<t) (hj : j<t) : ((1<<<(t*t))-1 : Nat).testBit (i*t+j)=true := by
  have le:=Nat.mul_le_mul_right t (show i+1≤t by omega)
  rw [Nat.add_mul] at le;simp at le
  have lt : i*t+j<t*t := by omega
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,lt]
private theorem seeTag (a b : Mod3.Tap) (p s : Nat) (v : Bool) :
    (match (tag a p s).orElse (fun _=>tag b p s) with
     | none => v
     | some c => if c=0 then false else if c=1 then true else !v)= readAt [a,b] p s v := by
  by_cases ha : a.wire=s ∧ a.places.testBit p=true <;> by_cases hb : b.wire=s ∧ b.places.testBit p=true <;>
    by_cases az : a.sub=0 <;> by_cases ao : a.sub=1 <;> by_cases bz : b.sub=0 <;> by_cases bo : b.sub=1 <;> simp [tag,readAt,Mod3.Tap.see,ha,hb,az,ao,bz,bo]

private theorem portReads (t off k e i j p s : Nat) (hi : i<t) (hj : j<t) (he : e<k)
    (fits : off+3*(2^k-1)≤t) (a b : Mod3.Tap) (v : Bool)
    (fa : ∀ c : Fin 3, classAt off k e c i ↔ tag a p s=some c)
    (fb : ∀ c : Fin 3, classAt off k e c j ↔ tag b p s=some c) :
    let pick:=sel t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) off k e
    KardashevListedLanes.read (i*t+j) pick.1 pick.2.1 pick.2.2 v = readAt [a,b] p s v := by
  have result := selection t off k e i j hi hj he fits (tag a p s) (tag b p s) v fa fb
  rw [selectCall] at result
  exact result.trans (seeTag ..)

private theorem revWire (xs : List Bool) (u : Nat) (le : u<xs.length) :
    xs.reverse.getD (xs.length-1-u) false=xs.getD u false := by
  have b : xs.length-1-u<xs.length := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_reverse,b,le,show xs.length-1-(xs.length-1-u)=u by omega]

private theorem valBit (m n i lane : Nat) (hm : m.testBit lane=true) :
    (bitAll m n i).testBit lane=n.testBit i := by
  have h : (n>>>i)%2<2 := Nat.mod_lt _ (by decide)
  have e : n.testBit i = decide ((n>>>i)%2=1) := by simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  by_cases z : (n>>>i)%2=1
  · simp [bitAll,hm,z,e]
  · have zero : (n>>>i)%2=0 := by omega
    simp [bitAll,zero,e]
private theorem anf (op : Nat) (a b : Bool) :
    (((op.testBit 0) ^^ (b && ((op.testBit 0) ^^ (op.testBit 1)))) ^^
      (a && (((op.testBit 0) ^^ (op.testBit 2)) ^^ (b && (((op.testBit 0 ^^ op.testBit 1) ^^ op.testBit 2) ^^ op.testBit 3))))) =
    op.testBit (2*a.toNat+b.toNat) := by
  cases a <;> cases b <;> cases h0 : op.testBit 0 <;> cases h1 : op.testBit 1 <;>
    cases h2 : op.testBit 2 <;> cases h3 : op.testBit 3 <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,h0,h1,h2,h3] <;> rfl

private theorem stageEq (n i all lane : Nat) (g : Gate) (pa pb : Nat × Nat × Nat) (xs : List Bool)
    (ts : List Mod3.Tap) (len : xs.length=n+i) (ha : g.a<n+i) (hb : g.b<n+i) (live : all.testBit lane=true)
    (aRead : ∀v, KardashevListedLanes.read lane pa.1 pa.2.1 pa.2.2 v=readAt ts (2*i) g.a v)
    (bRead : ∀v, KardashevListedLanes.read lane pb.1 pb.2.1 pb.2.2 v=readAt ts (2*i+1) g.b v) :
    KardashevListedLanes.gate lane (mkStage n i all g pa pb) xs.reverse=g.evalTapped ts i xs := by
  have ra : xs.reverse.getD (n+i-1-g.a) false=xs.getD g.a false := by rw [←len];exact revWire xs _ (by omega)
  have rb : xs.reverse.getD (n+i-1-g.b) false=xs.getD g.b false := by rw [←len];exact revWire xs _ (by omega)
  simp only [KardashevListedLanes.gate,mkStage,ra,rb,aRead,bRead,Nat.testBit_xor,valBit _ _ _ _ live,Gate.evalTapped]
  exact anf .. 
end KardashevListedMasks
namespace KardashevListedMasks
open Mod3
private def fans (gs : List Gate) (out s : Nat) := (placesOf gs out s).length
private def counts (W : Nat) (pre : List Gate) := pack 256 W (fun s=>degree s pre)
private structure Layout (gs : List Gate) (out W t fan off I J : Nat) (a b : Mod3.Tap) : Prop where
  hi : I<t
  hj : J<t
  size : gs.length≤100
  fanAt : ∀ s, s<W → (fan>>>(8*s) &&& 255)=fans gs out s
  offAt : ∀ s, s<W → (off>>>(32*s) &&& 0xffffffff)=start (fans gs out) s
  fits : ∀ s, s<W → start (fans gs out) s+3*(2^fans gs out s-1)≤t
  first : ∀ s, s<W → ∀ e p, (placesOf gs out s)[e]?=some p → ∀ c : Fin 3,
    classAt (start (fans gs out) s) (fans gs out s) e c I ↔ tag a p s=some c
  second : ∀ s, s<W → ∀ e p, (placesOf gs out s)[e]?=some p → ∀ c : Fin 3,
    classAt (start (fans gs out) s) (fans gs out s) e c J ↔ tag b p s=some c

private theorem Layout.read {gs out W t fan off I J a b} (l : Layout gs out W t fan off I J a b)
    (s e p cnt : Nat) (hs : s<W) (loc : (placesOf gs out s)[e]?=some p)
    (digit : (cnt>>>(8*s) &&& 255)=e) (v : Bool) :
    let port:=getPort t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) fan off cnt s
    KardashevListedLanes.read (I*t+J) port.1 port.2.1 port.2.2 v=readAt [a,b] p s v := by
  dsimp only [getPort]
  rw [l.fanAt s hs,l.offAt s hs,digit]
  exact portReads _ _ _ _ _ _ _ _ l.hi l.hj (List.getElem?_eq_some_iff.mp loc |>.choose) (l.fits s hs) a b v (l.first s hs e p loc) (l.second s hs e p loc)

private theorem sim {gs out W t fan off I J a b} (l : Layout gs out W t fan off I J a b)
    (n : Nat) (Wsize : n+gs.length=W) (pre todo : List Gate) (decomp : gs=pre++todo)
    (w : List Bool) (len : w.length=n+pre.length) (wired : wiredFrom (n+pre.length) todo=true) :
    let rep:=compile n t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) fan off pre.length (counts W pre) todo
    rep.1=counts W gs ∧ KardashevListedLanes.runOne (I*t+J) rep.2 w.reverse=(runTappedFrom [a,b] pre.length todo w).reverse := by
  induction todo generalizing pre w with
  | nil => simp only [List.append_nil] at decomp;subst gs;exact ⟨rfl,rfl⟩
  | cons g tail ih =>
    let all:=(1<<<(t*t))-1
    let blk:=(1<<<t)-1
    let low:=lowBits t t
    let k:=pre.length
    let cnt:=counts W pre
    let cnt1:=visit cnt g.a
    let pa:=getPort t all blk low fan off cnt g.a
    let pb:=getPort t all blk low fan off cnt1 g.b
    let after:=pre++[g]
    have extend : gs=after++tail := by simpa [after] using decomp
    have lv : after.length=k+1 := by simp [after,k]
    have prefixLen : pre.length+1≤gs.length := by simp [decomp]
    have overall:=l.size
    simp only [wiredFrom,Bool.and_eq_true,decide_eq_true_eq] at wired
    obtain ⟨⟨ha,hb⟩,restW⟩:=wired
    have sa : g.a<W := by omega
    have sb : g.b<W := by omega
    have next : cnt1=pack 256 W (fun s=>degree s pre + tick g.a s) := increment W g.a _ sa
    have second : visit cnt1 g.b=counts W after := by
      rw [next];unfold visit
      rw [increment W g.b _ sb];apply packCong
      intro s _;simp [after,degreeAppend,degree,Nat.add_assoc]
    have smallPre (s : Nat) : degree s pre<255 := by have := degreeBound pre s;omega
    have da : (cnt >>> (8*g.a) &&& 255)=degree g.a pre := field8 W g.a _ (fun s _ => by have:=smallPre s;omega) sa
    have db : (cnt1 >>> (8*g.b) &&& 255)=degree g.b pre + tick g.a g.b := by
      rw [next];apply field8
      · intro s _;have :=smallPre s;by_cases eq : g.a=s <;> simp [tick,eq] <;> omega
      · exact sb
    have atA := leftOccurrence pre tail g out
    have atB := rightOccurrence pre tail g out
    rw [←decomp] at atA atB
    have eval : KardashevListedLanes.gate (I*t+J) (mkStage n k all g pa pb) w.reverse=g.evalTapped [a,b] k w :=
      stageEq n k all _ g pa pb w [a,b] len ha hb (fullBit t I J l.hi l.hj)
        (fun v=>l.read g.a _ _ cnt sa atA da v) (fun v=>l.read g.b _ _ cnt1 sb atB db v)
    have step:=ih after extend (w++[g.evalTapped [a,b] k w]) (by simp [len,lv,k,Nat.add_assoc]) (by simpa [lv,k,Nat.add_assoc] using restW)
    dsimp only at step ⊢
    rw [lv] at step
    change (compile n t all blk low fan off (k+1) (visit cnt1 g.b) tail).1=counts W gs ∧
      KardashevListedLanes.runOne (I*t+J) (mkStage n k all g pa pb :: (compile n t all blk low fan off (k+1) (visit cnt1 g.b) tail).2) w.reverse =
      (runTappedFrom [a,b] (k+1) tail (w++[g.evalTapped [a,b] k w])).reverse
    rw [second]
    simp only [KardashevListedLanes.runOne,eval]
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] using step

theorem pair_lane : KardashevListedCase.pair.Statement := by
  intro n gs out hw ho size limit a ma b mb
  let W:=n+gs.length
  let f:=fans gs out
  let fan:=fanoutsP out gs
  let off:=offWord f W
  let t:=start f W
  have fr : KardashevListedLanes.frame n gs out = direct n gs out fan off t := frame_data n gs out hw ho size
  rw [fr] at limit
  change t<2^32 at limit
  obtain ⟨I,hi,aWorks⟩:=positionOfTap gs out W a ma
  obtain ⟨J,hj,bWorks⟩:=positionOfTap gs out W b mb
  change I<t at hi;change J<t at hj
  have fGood (s : Nat) (hs : s<W) : (fan>>>(8*s) &&& 255)=f s := by
    have e : fan=pack 256 W f := by
      dsimp only [fan]
      rw [fanPacked W n out gs ho (by omega) hw]
      apply packCong;intro j _;exact (fanEq gs out j).symm
    rw [e];exact field8 W s f (fun j _=>fanSmall gs out j size) hs
  have offsSmall (j : Nat) (h : j<W) : start f j<2^32 :=
    Nat.lt_of_le_of_lt (startMono f (Nat.le_of_lt h)) limit
  have offEq : off=pack (2^32) W (start f) := offPacked f W offsSmall
  have aligned : Layout gs out W t fan off I J a b :=
    ⟨hi,hj,size,fGood,fun s hs=>offEq ▸ field32 W s _ offsSmall hs,
      fun s hs=>startMono f (show s+1≤W by omega),aWorks,bWorks⟩
  let all:=(1<<<(t*t))-1
  let blk:=(1<<<t)-1
  let low:=lowBits t t
  let rep:=compile n t all blk low fan off 0 0 gs
  have correct : prepared n t all blk low fan off gs=rep := by
    unfold prepared;rw [compile_spec]
  have clean : counts W []=0 := by change pack 256 W (fun _=>0)=0;exact packZero ..
  have run (r : Nat) : rep.1=counts W gs ∧ KardashevListedLanes.runOne (I*t+J) rep.2 (bits n r).reverse=(runTappedFrom [a,b] 0 gs (bits n r)).reverse := by
    have z:=sim aligned n rfl [] gs (by simp) (bits n r) (by simp [bits]) (by simpa using hw)
    simpa only [List.length_nil,clean] using z
  have dOut : (rep.1 >>> (8*out) &&& 255)=degree out gs := by
    rw [(run 0).1]
    exact field8 W out _ (fun j _=>by have:=degreeBound gs j;omega) ho
  refine ⟨I*t+J,?_,?_⟩
  · rw [fr];exact fullBit t I J hi hj
  · intro r
    rw [fr]
    let vals:=runTappedFrom [a,b] 0 gs (bits n r)
    have len (ts : List Mod3.Tap) (i : Nat) (g : List Gate) (x : List Bool) : (runTappedFrom ts i g x).length=x.length+g.length := by
      induction g generalizing i x with
      | nil => simp [runTappedFrom]
      | cons gate g ih => simp [runTappedFrom,ih];omega
    have vl : vals.length=W := by simp [vals,len,bits,W]
    have vx : vals.reverse.getD (W-1-out) false=vals.getD out false := by rw [←vl];exact revWire vals out (by omega)
    dsimp only [KardashevListedLanes.value,direct]
    change KardashevListedLanes.read (I*t+J) _ _ _ ((KardashevListedLanes.runOne (I*t+J) (prepared n t all blk low fan off gs).2 (bits n r).reverse).getD (W-1-out) false)=_
    rw [correct,(run r).2]
    change KardashevListedLanes.read (I*t+J) _ _ _ (vals.reverse.getD (W-1-out) false)=_
    rw [vx]
    exact aligned.read out _ _ rep.1 ho (outputOccurrence gs out) dOut _
end KardashevListedMasks
theorem _root_.Tap.tap_listed_sound : Tap.tap_listed_sound.Statement :=
  KardashevListedCase.link KardashevListedMasks.pair_lane KardashevListedCase.scalarProof

end ModuloProofModule8

namespace ModuloProofModule9
theorem _root_.Tap.tap_free_by_list (normal : Tap.tap_normalize_pair.Statement) (listed : Tap.tap_listed_sound.Statement) : Tap.tap_free_sound.Statement := by
  intro n gs out f rows yes agree a b claim
  have guard := yes
  simp only [Mod3.tapFreeB,Bool.and_eq_true,decide_eq_true_eq] at guard
  obtain ⟨u,hu,v,hv,co⟩ := normal n gs out f a b guard.1.1.1 guard.1.1.2 claim
  exact listed n gs out f rows yes agree u hu v hv co

end ModuloProofModule9

namespace ModuloProofModule10
-- The closing proof of cut tap_free_by_list: written from names, and judged like any other answer.

theorem _root_.Tap.tap_free_sound : Tap.tap_free_sound.Statement := Tap.tap_free_by_list Tap.tap_normalize_pair Tap.tap_listed_sound

end ModuloProofModule10

namespace KardashevModFourRows
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem part0_ok : part0.all safe = true := by decide +kernel
theorem part1_ok : part1.all safe = true := by decide +kernel
theorem part2_ok : part2.all safe = true := by decide +kernel
theorem part3_ok : part3.all safe = true := by decide +kernel
theorem part4_ok : part4.all safe = true := by decide +kernel
theorem part5_ok : part5.all safe = true := by decide +kernel
theorem part6_ok : part6.all safe = true := by decide +kernel
theorem part7_ok : part7.all safe = true := by decide +kernel
theorem part8_ok : part8.all safe = true := by decide +kernel
theorem part9_ok : part9.all safe = true := by decide +kernel
theorem part10_ok : part10.all safe = true := by decide +kernel
theorem part11_ok : part11.all safe = true := by decide +kernel
theorem part12_ok : part12.all safe = true := by decide +kernel
theorem part13_ok : part13.all safe = true := by decide +kernel
theorem part14_ok : part14.all safe = true := by decide +kernel
theorem part15_ok : part15.all safe = true := by decide +kernel
theorem part16_ok : part16.all safe = true := by decide +kernel
theorem part17_ok : part17.all safe = true := by decide +kernel
theorem part18_ok : part18.all safe = true := by decide +kernel
theorem checked : allRows.all safe = true := by
  simp only [allRows,List.flatten_cons,List.flatten_nil,List.all_append,part0_ok, part1_ok, part2_ok, part3_ok, part4_ok, part5_ok, part6_ok, part7_ok, part8_ok, part9_ok, part10_ok, part11_ok, part12_ok, part13_ok, part14_ok, part15_ok, part16_ok, part17_ok, part18_ok,List.all_nil,Bool.and_self]
end KardashevModFourRows

open Mod3
theorem Mod3.four_zero_no_taps : Mod3.four_zero_no_taps.Statement := by
  intro D x mem path far
  obtain ⟨a,b,h⟩ := Tap.reach_keeps_taps 4 D (unpack 7 x) 4 path far
  have safe := List.all_eq_true.mp KardashevModFourRows.checked x mem
  have pass {α : Type} (v : Nat) (k : Nat → α) : withNat v k=k v := by cases v <;> rfl
  have unfoldK {α : Type} (k w : Nat) (f : List Gate → α) : unpackK k w f = f (unpack k w) := by
    induction k generalizing w f with
    | zero => rfl
    | succ k ih => simpa only [unpackK,unpack,pass] using ih (w/4096) (fun tail => f (⟨w%16,(w/16)%16,(w/256)%16⟩::tail))
  have szUnpack (k x : Nat) : (unpack k x).length=k := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp [unpack,ih]
  unfold KardashevModFourRows.safe at safe
  rw [unfoldK] at safe
  have hfree := Tap.tap_free_sound 4 (unpack 7 x) 10 (sym 4) KardashevModFourRows.testRows safe (by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j,_,rfl⟩
    rfl)
  apply hfree a b
  simpa only [szUnpack] using h
