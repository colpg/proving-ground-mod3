import Mod3.Statements
namespace FourModuloCompactBasis
open Mod3 KardashevFourNormal KardashevModuloNormal KardashevFourChain KardashevModuloBridge KardashevSmallRUP KardashevFourRUP
theorem word_eq {n v w : Nat} (h : ∀ k, k < n → v.testBit k = w.testBit k) :
    v % 2 ^ n = w % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simp [Nat.testBit_mod_two_pow, hk, h k hk]
  · simp [Nat.testBit_mod_two_pow, hk]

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

theorem run_append (pre tail : List Gate) (xs : List Bool) :
    run (pre++tail) xs = run tail (run pre xs) := by
  induction pre generalizing xs with
  | nil => rfl
  | cons g pre ih => exact ih (xs++[g.eval xs])

theorem pget {C : List Gate} {i : Nat} (hi : i<C.length) : point C i=C[i] := by simp [point,List.getD_eq_getElem?_getD,hi]

theorem slice {C : List Gate} {i : Nat} (hi : i<C.length) :
    C=C.take i++point C i::C.drop (i+1) := by rw [pget hi,List.getElem_cons_drop,List.take_append_drop]

theorem prefix_read (post : List Gate) (xs : List Bool) {j : Nat} (hj : j<xs.length) :
    (run post xs).getD j false=xs.getD j false := by
  induction post generalizing xs with
  | nil => rfl
  | cons g rest ih =>
    change (run rest _).getD j false=_
    rw [ih (xs++[g.eval xs]) (by simp;omega),getD_snoc_ne (Nat.ne_of_lt hj)]

theorem primary_wire (C : List Gate) {j : Nat} (hj : j<4) (t : Nat) : wire C j t=t.testBit j := by
  unfold wire
  rw [prefix_read _ _ (by simpa [bits] using hj)]
  simp [bits,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj]

structure InputsAt (C : List Gate) (i : Nat) : Prop where
  ab : (point C i).a < (point C i).b
  high : (point C i).b < 4+i
  op : (point C i).op < 16
  ess : Essential (point C i).op

theorem pins_at {C} (h : Normal C) {i : Nat} (hi : i<7) : InputsAt C i := by
  have index : i<C.length := h.length ▸ hi
  have eq := slice index
  have p := h.pins _ _ _ eq
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt index)] at p
  exact ⟨p.1,p.2,h.small _ _ _ eq,h.ess _ _ _ eq⟩

theorem op_at {C} (h : Normal C) {i : Nat} (hi : i<7) (t : Nat) :
    wire C (4+i) t = tab (point C i).op (wire C (point C i).a t) (wire C (point C i).b t) := by
  let g:=point C i
  let xs:=run (C.take i) (bits 4 t)
  have ix : i<C.length := h.length ▸ hi
  have eq := slice ix
  have inLen : xs.length=4+i := by simp [xs,run_length,bits,Nat.min_eq_left (Nat.le_of_lt ix)]
  have e (j : Nat) (hj : j<(xs++[g.eval xs]).length) :
      wire C j t = (xs++[g.eval xs]).getD j false := by
    unfold wire
    conv => lhs; arg 1; rw [eq,run_append]
    exact prefix_read (C.drop (i+1)) _ hj
  have pin := pins_at h hi
  have a : g.a<xs.length := by simp only [inLen];exact Nat.lt_trans pin.ab pin.high
  have b : g.b<xs.length := by simp only [inLen];exact pin.high
  have arg (j : Nat) (hj : j<xs.length) : wire C j t=xs.getD j false := by
    rw [e _ (by simp;omega),getD_snoc_ne (Nat.ne_of_lt hj)]
  change _ = tab g.op (wire C g.a t) (wire C g.b t)
  rw [arg _ a,arg _ b,←inLen,e _ (by simp),getD_snoc_eq]
  rfl

theorem inner_wire_zero {C} (h : Normal C) {j : Nat} (hj : j<10) : wire C j 0=false := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases p : j<4
    · rw [primary_wire _ p]; simp
    · let i:=j-4
      have ix : i<7 := by dsimp [i];omega
      have ixC : i<C.length := h.length ▸ ix
      have eq := slice ixC
      have len := h.length
      have later : C.drop (i+1)≠[] := by
        intro z
        have q := congrArg List.length z
        simp [len,i] at q;omega
      have zero := h.zero _ _ _ eq later
      have pin := pins_at h ix
      have a := Nat.lt_trans pin.ab pin.high
      have b := pin.high
      have id : j=4+i := by dsimp [i];omega
      calc
        wire C j 0 = tab (point C i).op (wire C (point C i).a 0) (wire C (point C i).b 0) := by
          conv => lhs;arg 2;rw [id]
          exact op_at h ix 0
        _ = false := by
          rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
          exact zero

theorem final_wire {C} (h : Normal C) {t : Nat} (ht : t<16) :
    wire C 10 t = sym 9 (bits 4 t) := h.computes t ht

theorem used_at {C} (h : Normal C) {i : Nat} (hi : i<6) :
    ∃ k, i<k ∧ k<7 ∧ uses (point C k) (4+i) := by
  have ix : i<C.length := by rw [h.length];omega
  have len := h.length
  have nz : C.drop (i+1)≠[] := by
    intro z; have q := congrArg List.length z; simp [len] at q;omega
  obtain ⟨d,hd,yes⟩ := h.used _ _ _ (slice ix) nz
  obtain ⟨k,hk,eq⟩ := List.mem_drop_iff_getElem.mp hd
  refine ⟨i+1+k,by omega,by omega,?_⟩
  rw [pget (by omega),eq]
  simpa [Nat.min_eq_left (Nat.le_of_lt ix)] using yes

theorem labels_at {C} (h : Normal C) {i j : Nat} (hi : i<7) (hj : j+1<4)
    (yes : uses (point C i) (j+1)) : ∃ k, k≤i ∧ uses (point C k) j := by
  have ix : i<C.length := h.length ▸ hi
  obtain ⟨d,hd,y⟩ := h.labels _ _ _ _ (slice ix) hj yes
  rcases List.mem_append.mp hd with e|e
  · obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp e
    have small : k<i := by simp at hk;omega
    refine ⟨k,by omega,?_⟩
    have e' : C[k]=d := by simpa [List.getElem_take] using eq
    rw [pget (by omega),e'];exact y
  · exact ⟨i,Nat.le_refl _,(List.mem_singleton.mp e) ▸ y⟩

theorem order_at {C} (h : Normal C) {i : Nat} (hi : i<5)
    (no : ¬uses (point C (i+1)) (4+i)) : key (point C i)≤key (point C (i+1)) := by
  have len := h.length
  have ix : i<C.length := by omega
  have iy : i+1<C.length := by omega
  have eq := slice ix
  rw [List.drop_eq_getElem_cons iy,←pget iy] at eq
  have nz : C.drop (i+1+1)≠[] := by
    intro z; have q := congrArg List.length z; simp [len] at q;omega
  apply h.sorted _ _ _ _ eq nz
  simpa [Nat.min_eq_left (Nat.le_of_lt ix)] using no


def address : Atom → Nat
| .const _ => 0
| .pick i a b => ([0,6,16,31,52,80,116].getD i 0)+ b*(b-1)/2 + a
| .op i k => 161+4*i+k
| .inner i t => 189+15*i+(t-1)


def atomSame : Atom → Atom → Bool
  | .const a,.const b => a==b
  | .pick i a b,.pick j c d => i==j && a==c && b==d
  | .op i a,.op j b => i==j && a==b
  | .inner i a,.inner j b => i==j && a==b
  | _,_ => false
theorem atomSame_iff {a b : Atom} : atomSame a b=true ↔ a=b := by
  cases a <;> cases b <;> simp [atomSame,and_assoc]
abbrev Term := Atom × Bool
def hit (c : Clause) (x : Term) : Bool :=
  match x.1 with
  | .const b => b != x.2
  | a => (atomSame (decode (address a)) a) && (if x.2 then c.pos else c.neg).testBit (address a)

theorem hit_sound (C : List Gate) (c : Clause) (x : Term) (ok : hit c x=true)
    (miss : ¬Holds (assignment C) c) : eval C x.1 ≠ x.2 := by
  obtain ⟨a,b⟩:=x
  cases a with
  | const z => simpa [hit,eval] using ok
  | _ =>
    simp only [hit,Bool.and_eq_true,atomSame_iff] at ok
    intro e
    have ⟨same,inside⟩ := ok
    cases b with
    | false =>
      apply miss (Or.inr ⟨_,inside,?_⟩)
      unfold assignment
      rw [same,e]
      exact Bool.false_ne_true
    | true =>
      apply miss (Or.inl ⟨_,inside,?_⟩)
      unfold assignment
      rw [same]
      exact e

def Miss (C : List Gate) (xs : List Term) : Prop := ∀ x∈xs, eval C x.1 ≠ x.2

theorem all_miss {C : List Gate} {c : Clause} {xs : List Term} (ok : xs.all (hit c)=true)
    (miss : ¬Holds (assignment C) c) : Miss C xs := by
  intro x hx
  exact hit_sound C c x ((List.all_eq_true.mp ok) x hx) miss

def signal (j t : Nat) : Atom :=
  if j<4 then .const (t.testBit j)
  else if j=10 then .const (sym 9 (bits 4 t))
  else if t=0 then .const false
  else .inner (j-4) t

theorem signal_eval {C : List Gate} (n : Normal C) {j t : Nat} (hj : j≤10) (ht : t<16) :
    eval C (signal j t)=wire C j t := by
  unfold signal
  split
  next h => exact (primary_wire C h t).symm
  next h =>
    split
    next e => subst j; exact (final_wire n ht).symm
    next e =>
      split
      next z => subst t;exact (inner_wire_zero n (by omega)).symm
      next _ =>
        change wire C (4+(j-4)) t = _
        rw [show 4+(j-4)=j by omega]

def pairs (i : Nat) : List (Nat × Nat) :=
  (List.range (4+i)).flatMap fun b => (List.range b).map fun a => (a,b)
theorem pair_mem {i a b : Nat} : (a,b)∈pairs i ↔ a<b ∧ b<4+i := by
  constructor
  · intro h
    obtain ⟨b',hb,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨a',ha,eq⟩ := List.mem_map.mp hp
    cases eq
    exact ⟨List.mem_range.mp ha,List.mem_range.mp hb⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩⟩

def select (i a b : Nat) (w : Bool) : Term := (.pick i a b,w)
def fnTerm (i k : Nat) (w : Bool) : Term := (.op i k,w)

theorem chosen (C : List Gate) (i : Nat) :
    eval C (.pick i (point C i).a (point C i).b)=true := by simp [eval]

theorem chosen_eq {C : List Gate} {i a b : Nat} (h : eval C (.pick i a b) ≠ false) :
    (point C i).a=a ∧ (point C i).b=b := by simpa [eval] using h

theorem bits_different {n m : Nat} (a : n<16) (b : m<16) (ne : n≠m) :
    ∃ k, k<4 ∧ n.testBit k= !(m.testBit k) := by
  apply Classical.byContradiction;intro h
  have e (k : Nat) (hk : k<4) : n.testBit k=m.testBit k := by
    have hh : n.testBit k ≠ !(m.testBit k) := fun e => h ⟨k,hk,e⟩
    cases x : n.testBit k <;> cases y : m.testBit k <;> simp_all only [Bool.not_true,Bool.not_false]
  have v := word_eq e
  exact ne (by simpa only [show 2^4=16 by decide,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using v)

inductive Rule where
| choose (i : Nat)
| unique (i a b c d : Nat)
| essential (i q : Nat)
| evalGate (i a b t : Nat) (left right z : Bool)
| used (i : Nat)
| order (i a b c d : Nat)
| label (i j a b : Nat)
| block (idx : Nat)

def possible (i : Nat) : List Term := (pairs i).map fun (a,b) => select i a b true
def tableMismatch (i op : Nat) : List Term := (List.range 4).map fun k => fnTerm i k (!(op.testBit k))
def reads (indices : List Nat) (j : Nat) : List Term :=
  indices.flatMap fun k => ((pairs k).filter fun (a,b) => a==j || b==j).map fun (a,b) => select k a b true

def gateTerms (i a b t : Nat) (left right z : Bool) : List Term :=
    [select i a b false,(signal a t,!left),(signal b t,!right),(signal (4+i) t,!z),
     fnTerm i (2*left.toNat+right.toNat) z]

def row (idx : Nat) : Nat := KardashevModFourRows.allRows.getD idx 0
def blockTerms (code : Nat) : List Term :=
  (List.range 7).flatMap fun i =>
    let g:=point (unpack 7 code) i
    select i g.a g.b false::tableMismatch i g.op

def Rule.terms : Rule → List Term
| .choose i => possible i
| .unique i a b c d => [select i a b false, select i c d false]
| .essential i q => tableMismatch i q
| .evalGate i a b t left right z => gateTerms i a b t left right z
| .used i => reads ((List.range 7).drop (i+1)) (4+i)
| .order i a b c d => [select i a b false,select (i+1) c d false]
| .label i j a b => select i a b false::reads (List.range (i+1)) j
| .block idx => blockTerms (row idx)

def Rule.valid : Rule → Bool
| .choose i => decide (i<7)
| .unique _ a b c d => decide (a≠c ∨ b≠d)
| .essential i q => decide (i<7) && [0,15,12,3,10,5].contains q
| .evalGate i a b t _ _ _ => decide (i<7 ∧ a<4+i ∧ b<4+i ∧ t<16)
| .used i => decide (i<6)
| .order i a b c d => decide (i<5 ∧ a<b ∧ c<d ∧ c≠4+i ∧ d≠4+i ∧ 12*d+c<12*b+a)
| .label i j a b => decide (i<7 ∧ j+1<4 ∧ (a=j+1 ∨ b=j+1))
| .block idx => decide (idx<KardashevModFourRows.allRows.length)

theorem chosen_in {C : List Gate} (n : Normal C) {i : Nat} (hi : i<7) :
    select i (point C i).a (point C i).b true ∈ possible i := by
  have v:=pins_at n hi
  exact List.mem_map.mpr ⟨_,pair_mem.mpr ⟨v.ab,v.high⟩,rfl⟩

theorem reads_mem {C : List Gate} (n : Normal C) {j k : Nat} {indices : List Nat}
    (hk : k<7) (idx : k∈indices) (yes : uses (point C k) j) :
    select k (point C k).a (point C k).b true∈reads indices j := by
  have pins:=pins_at n hk
  apply List.mem_flatMap.mpr
  refine ⟨k,idx,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨pair_mem.mpr ⟨pins.ab,pins.high⟩,?_⟩,rfl⟩⟩
  simpa [uses] using yes

theorem same_table {C : List Gate} {i q : Nat} (si : (point C i).op<16) (sq : q<16)
    (m : Miss C (tableMismatch i q)) : (point C i).op=q := by
  apply Classical.byContradiction
  intro neq
  obtain ⟨k,hk,bit⟩:=bits_different si sq neq
  exact m _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩) bit

theorem excluded {q : Nat} (h : q∈[0,15,12,3,10,5]) : ¬Essential q := by
  have ev (x : Nat) (hx : x=0 ∨ x=15 ∨ x=12 ∨ x=3 ∨ x=10 ∨ x=5) : ¬Essential x := by
    rcases hx with h|h|h|h|h|h <;> subst x <;> unfold Essential <;> decide
  apply ev
  simpa using h

theorem miss_gate {C : List Gate} (n : Normal C) {i a b t : Nat} {left right z : Bool}
    (hi : i<7) (ha : a<4+i) (hb : b<4+i) (ht : t<16)
    (m : Miss C (gateTerms i a b t left right z)) : False := by
  obtain ⟨aE,bE⟩:=chosen_eq (m _ (List.mem_cons_self))
  have dbl (x y : Bool) (h : x≠ !y) : x=y := by cases x <;> cases y <;> simp_all
  have get (j : Nat) (y : Bool) (bound : j≤10) (mem : (signal j t,!y)∈gateTerms i a b t left right z) : wire C j t=y := by
    have h:=m _ mem
    change eval C (signal j t)≠ !y at h
    rw [signal_eval n bound ht] at h
    exact dbl _ _ h
  have ar:=get a left (by omega) (by simp [gateTerms])
  have br:=get b right (by omega) (by simp [gateTerms])
  have out:=get (4+i) z (by omega) (by simp [gateTerms])
  have value:=op_at n hi t
  rw [aE,bE,ar,br,out] at value
  exact m _ (by simp [gateTerms] : fnTerm i (2*left.toNat+right.toNat) z ∈ _) value.symm

theorem len_unpack (n c : Nat) : (unpack n c).length=n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [unpack,ih]
theorem unpack_small (n c : Nat) (g : Gate) (mem : g∈unpack n c) : g.op<16 := by
  induction n generalizing c with
  | zero => cases mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with e|e
    · rw [e];exact Nat.mod_lt _ (by decide)
    · exact ih _ e

theorem miss_block {C : List Gate} (n : Normal C) (code : Nat) (miss : Miss C (blockTerms code)) :
    C=unpack 7 code := by
  have len:=len_unpack 7 code
  apply List.ext_getElem (n.length.trans len.symm)
  intro i ix iy
  have hi : i<7 := by simpa [n.length] using ix
  let g:=point (unpack 7 code) i
  have all (x : Term) (mem : x∈select i g.a g.b false :: tableMismatch i g.op) :
      eval C x.1≠x.2 := miss _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,mem⟩)
  obtain ⟨a,b⟩ := chosen_eq (all _ List.mem_cons_self)
  have small : g.op<16 := unpack_small 7 code g (by simp [g,pget iy])
  have op:=same_table (pins_at n hi).op small (fun x hx => all x (List.mem_cons_of_mem _ hx))
  rw [←pget ix,←pget iy]
  change point C i=g
  cases e : point C i with
  | mk u v w =>
    cases eg : g with
    | mk uu vv ww =>
      simp only [e,eg] at a b op
      subst_vars
      rfl

theorem rule_contra {C : List Gate} (n : Normal C)
    (missing : ∀ x∈KardashevModFourRows.allRows, C≠unpack 7 x) (r : Rule) (valid : r.valid=true)
    (m : Miss C r.terms) : False := by
  cases r with
  | choose i => exact m _ (chosen_in n (of_decide_eq_true valid)) (chosen C i)
  | unique i a b c d =>
    obtain ⟨aa,bb⟩:=chosen_eq (m _ List.mem_cons_self)
    obtain ⟨cc,dd⟩:=chosen_eq (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have neq : a≠c ∨ b≠d := of_decide_eq_true valid
    omega
  | essential i q =>
    simp only [Rule.valid,Bool.and_eq_true] at valid
    obtain ⟨i7,bad⟩ := valid
    have hi : i<7 := of_decide_eq_true i7
    have hb : q∈[0,15,12,3,10,5] := List.contains_iff_mem.mp bad
    have small : q<16 := by simp at hb;omega
    have pins:=pins_at n hi
    have eq:=same_table pins.op small m
    exact excluded hb (eq ▸ pins.ess)
  | evalGate i a b t left right z =>
    obtain ⟨hi,ha,hb,ht⟩:=(of_decide_eq_true valid : i<7 ∧ a<4+i ∧ b<4+i ∧ t<16)
    exact miss_gate n hi ha hb ht m
  | used i =>
    obtain ⟨k,hk,h7,use⟩:=used_at n (of_decide_eq_true valid)
    have member : k∈(List.range 7).drop (i+1) := by
      apply List.mem_drop_iff_getElem.mpr
      refine ⟨k-(i+1),by simp;omega,?_⟩
      simp;omega
    exact m _ (reads_mem n h7 member use) (chosen C k)
  | order i a b c d =>
    obtain ⟨hi,ab,cd,cno,dno,lt⟩:=(of_decide_eq_true valid :
      i<5 ∧ a<b ∧ c<d ∧ c≠4+i ∧ d≠4+i ∧ 12*d+c<12*b+a)
    obtain ⟨x,y⟩:=chosen_eq (m _ List.mem_cons_self)
    obtain ⟨z,v⟩:=chosen_eq (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have no : ¬uses (point C (i+1)) (4+i) := by simp [uses,z,v,cno,dno]
    have ordered:=order_at n hi no
    simp only [key,x,y,z,v,Nat.max_eq_right (Nat.le_of_lt ab),Nat.min_eq_left (Nat.le_of_lt ab),
      Nat.max_eq_right (Nat.le_of_lt cd),Nat.min_eq_left (Nat.le_of_lt cd)] at ordered
    omega
  | label i j a b =>
    obtain ⟨hi,hj,used⟩:=(of_decide_eq_true valid : i<7 ∧ j+1<4 ∧ (a=j+1 ∨ b=j+1))
    obtain ⟨aa,bb⟩:=chosen_eq (m _ List.mem_cons_self)
    obtain ⟨k,hk,yes⟩:= labels_at n hi hj (by simpa [uses,aa,bb] using used)
    exact m _ (List.mem_cons_of_mem _ (reads_mem n (by omega) (List.mem_range.mpr (by omega)) yes)) (chosen C k)
  | block idx =>
    have small : idx<KardashevModFourRows.allRows.length := of_decide_eq_true valid
    have mem : row idx ∈ KardashevModFourRows.allRows := by simp [row,List.getD_eq_getElem?_getD,small]
    exact missing _ mem (miss_block n _ m)
def good (i : Nat) (r : Rule) : Bool := r.valid && r.terms.all (hit (front i))
def many : Nat → List Rule → Bool
| _, [] => true
| i, r::rs => good i r && many (i+1) rs

def Certified (lo hi : Nat) := ∀ i, lo≤i → i<hi → ∃ r, good i r=true

theorem from_many (i : Nat) (rs : List Rule) (h : many i rs=true) : Certified i (i+rs.length) := by
  induction rs generalizing i with
  | nil => intro j a b;simp at b;omega
  | cons r rs ih =>
    simp only [many,Bool.and_eq_true] at h
    intro j a b
    by_cases eq : j=i
    · exact eq ▸ ⟨r,h.1⟩
    · exact ih (i+1) h.2 j (by omega) (by simp at b;omega)

theorem certified_append {lo mid hi : Nat} (a : Certified lo mid) (b : Certified mid hi) : Certified lo hi := by
  intro j l h
  by_cases e : j<mid
  · exact a j l e
  · exact b j (by omega) h

theorem fromCert {lo hi} (cert : Certified lo hi) : BasisPart lo hi := by
  intro C normal missing i l h
  obtain ⟨r,hr⟩ := cert i l h
  simp only [good,Bool.and_eq_true] at hr
  apply Classical.byContradiction
  intro bad
  exact rule_contra normal missing r hr.1 (all_miss hr.2 bad)
def decode (x : Nat) : Rule :=
  match x % 8 with
  | 0 => .evalGate ((x >>> 3) % 8) ((x >>> 6) % 16) ((x >>> 10) % 16) ((x >>> 14) % 16) (x.testBit 18) (x.testBit 19) (x.testBit 20)
  | 1 => .unique ((x >>> 3) % 8) ((x >>> 6) % 8) ((x >>> 9) % 16) ((x >>> 13) % 16) ((x >>> 17) % 16)
  | 2 => .order ((x >>> 3) % 8) ((x >>> 6) % 8) ((x >>> 9) % 8) ((x >>> 12) % 8) ((x >>> 15) % 8)
  | 3 => .essential ((x >>> 3) % 8) ((x >>> 6) % 16)
  | 4 => .choose ((x >>> 3) % 8)
  | 5 => .used ((x >>> 3) % 8)
  | 6 => .label ((x >>> 3) % 8) ((x >>> 6) % 4) ((x >>> 8) % 4) ((x >>> 10) % 16)
  | _ => .block ((x >>> 3) % 512)
def readRules : Nat → Nat → List Rule
  | 0,_ => []
  | n+1,x => decode (x % (2^21)) :: readRules n (x >>> 21)
set_option maxRecDepth 15000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem c0 : Certified 0 45 := from_many 0 (readRules 45 0x806890062404592810c94846493232480302010c148460932304802120208940844a43224a11125048928044932224989124c08920080804205219025088128240940204991024c48126040921204801021084128220940104990824844124020931300981104c480242401002001908048440240201) (by decide +kernel)
private theorem c45 : Certified 45 90 := from_many 45 (readRules 45 0x41053108a1884504422802112110890084402190088ca00844086228411141a88a0cc45062228231141088a0444521a224020902084a0d425066128310941184a0842502212909092010080d405066028310141180a084050220290901200c880cb45061a2822d141068a04345219a2508d1282689) (by decide +kernel)
private theorem c90 : Certified 90 135 := from_many 90 (readRules 45 0x646510060804584820c240861254308a9984548c22a261150308a1984508c228261140308991844c4c220085008229021149508a2a645152228a89145408a28645142228a09145008a2644513122898114401020a841153208a9104544822a041143208a11045048228041132208989044c082242411) (by decide +kernel)
private theorem c135 : Certified 135 180 := from_many 135 (readRules 45 0x848510080806a048330241881208c0904204811024a881153408a9204545022a081143408a120450502200c900cb49061a4822d2410692043492a1a454cd22a469151348a81a450cd228469141348a01a44018a01865208b2904194810ca4a865153328a9194544ca2a065143328a1194504ca280651) (by decide +kernel)
private theorem c180 : Certified 180 225 := from_many 180 (readRules 45 0xa2a110086808a348431a4208d20d469066348311a4118d208469022349511a2a68d152468a8a345411a20109010c4908224835124198920c449046248211240889254448a9a24549122a289150448a1a244020a0208520d429066148310a41185208429022149510a2a685152428a8a145410a286851) (by decide +kernel)
private theorem c225 : Certified 225 270 := from_many 225 (readRules 45 0xa8ad100a480a6a485152423a9211549086a48415241aa920cd49062a482352410a92045492a2a454d522014501452908e948454a421a521052906a948334a418a5208d29042948114a4a8a5153528a929440282023a1211509086848414241aa120cd090628482342410a12045092a28454d422a4a11) (by decide +kernel)
private theorem c270 : Certified 270 315 := from_many 270 (readRules 45 0xc24196020caa10654c832a44195120ca810650c832844194120ca01064c8832624193020c8010618c4320151015d890aac485362428b1211d8908ac484362420b120d589066c483162411b1208589022c48029a02aad214d690a2b48475a422ad210d69082b48355a419ad20c569046b48215a408ad2) (by decide +kernel)
private theorem c315 : Certified 315 360 := from_many 315 (readRules 45 0xc180830d32986590c32c66196230cb0986580c32a86195330ca9186544c32a06194330ca1186504c32806193230c802160208b40845a6522cb211658c8b2c44596122cb01165508b2a64595222ca89165408b2864594222ca09165008b2644593122c981164010300841a6520cb210658c832c4419) (by decide +kernel)
private theorem c360 : Certified 360 405 := from_many 360 (readRules 45 0xa08194340ca120650503200c980cb4d061a6822d341069a0434d329a6590d32c66996234cb09a6580d32a86995334ca91a6544d32a06994334ca11a6504d32806990062c04596820cb40865a6532cb219658ccb2c46596132cb0196550cb2a66595232ca8996540cb2866594232ca0996500cb264659) (by decide +kernel)
private theorem c405 : Certified 405 450 := from_many 405 (readRules 45 0xc08995444ca9a26549132a28995044ca1a264020b02085a0d42d066168310b41185a0842d022169950b2c88596342cb12165850b2c08595442ca9a165490b2a28595042ca1a165090b2010180d40d066068310341181a0840d02206995032c88196340cb1206585032c08195440ca9a06549032a2819) (by decide +kernel)
private theorem c450 : Certified 450 495 := from_many 450 (readRules 45 0xcaa196450cb1a86589432c2a196050caa28654d432a4a195150c804360451b4218da1046d06a368331b4188da08c6d042368111b4ca8d96446cb1a365891b2c28d96046caa23654d1b2a48d95146ca82364021302189a1044d06a268331341889a08c4d04226811134ca8996444cb1a26589132c2899) (by decide +kernel)
private theorem c495 : Certified 495 540 := from_many 495 (readRules 45 0x19a9a0c54d046a682153408a9a6554cb22a658d532c4a996154cb02a6551532a6a9900a2c0a2968474b422a5a10d2d082968354b419a5a0c52d046968214b408a5a6552cb229658d4b2c4a596152cb02965514b2a6a595252c8050604743422a1a10d0d0828683543419a1a0c50d0468682143408a1a) (by decide +kernel)
private theorem c540 : Certified 540 585 := from_many 540 (readRules 45 0x23b1a1158d086c68416341ab1a0cd8d062c682363410b1a0458d32ac6591632c6b196258cb0ac6581632014d81556d0a6b68515b423ada1156d086b68415b41aada0cd6d062b68235b410ada0456d32ab65915b2c6ad96256cb0ab65815b2a8ad900a4c0a6a685153423a9a1154d086a68415341aa9a) (by decide +kernel)
private theorem c585 : Certified 585 630 := from_many 585 (readRules 45 0x2cc5a15e2d0ab168538b428c5a11e2d08b168438b420c5a0d62d067168318b411c5a0862d023169958b2c8c596362cb13164030302cc1a15e0d0ab0685383428c1a11e0d08b0684383420c1a0d60d0670683183411c1a0860d02306995832c8c196360cb13065858320151815d8d0aac685363428b1a) (by decide +kernel)
private theorem c630 : Certified 630 675 := from_many 630 (readRules 45 0xcad1900c6c0cb368639b430cda1666d0af368559b429cda1466d08f368459b421cda1066d06b368339b418cda08e6d043368119b4cacd96466c8062606393430c9a1664d0af2685593429c9a1464d08f2684593421c9a1064d06b2683393418c9a08e4d04326811934cac996464cb1b264030b030c5a) (by decide +kernel)
private theorem c675 : Certified 675 720 := from_many 675 (readRules 45 0x802213211090888480442019581a6ad0cf56865ab431d5a186ad0b356857ab42ad5a14ead0a356847ab422d5a10ead08356835ab419d5a0c6ad04756821ab408d5a00c8c0cf46865a3431d1a1868d0b346857a342ad1a14e8d0a346847a3422d1a10e8d08346835a3419d1a0c68d04746821a3408d1a) (by decide +kernel)
private theorem c720 : Certified 720 765 := from_many 720 (readRules 45 0xa646152230a89185408c20082076210ba9085d0842e642172210b89085c0842ca42164210b1908588842c242160210aa10854c842a442151210a8108400840ec22175110ba0885cc442e422171110b8088594442c822163110b1088584442c022154110a9888548442a222150110a188850844282221) (by decide +kernel)
private theorem c765 : Certified 765 810 := from_many 765 (readRules 45 0x866a141350a01a84018c0ec66172330b8198548cc200c2076310ba9885d0c42e662172310b89885c0c42ca62164310b1988588c42c262160310aa18854cc42a462151310a8188504c428062132310802181d88c2ea46174230b99185c88c2e246170230b29185908c2c646162230b09185808c2a8461) (by decide +kernel)
private theorem c810 : Certified 810 855 := from_many 810 (readRules 45 0xc286160430aa21854d0c2a486151430a8218402040ec82175410ba2085cd042e482171410b8208595042c882163410b1208585042c082154410a9a08549042a282150410803281d8d42ea6a174350b99a85c8d42e26a170350b29a8590d42c66a162350b09a8580d42a86a153350a91a8544d42a06a1) (by decide +kernel)
private theorem c855 : Certified 855 900 := from_many 855 (readRules 45 0xe48e171470b82385951c2c88e163470b12385851c2c08e154470a9a385491c2a28e150470804281d9142ea8a174450b9a285c9142e28a170450b2a28591142c68a162450b0a28581142a88a153450a9228545142a08a1008303b2185d50c2e886173430b92185c50c2e086165430b221858d0c2c4861) (by decide +kernel)
private theorem c900 : Certified 900 945 := from_many 900 (readRules 45 0x22a6210d31082989d94c2eaa6174530b9a985c94c2e2a6170530b2a985914c2c6a6162530b0a985814c2a8a6153530a929840284022a2210d11082889d9442eaa2174510b9a885c9442e2a2170510b2a88591442c6a2162510b0a88581442a8a2153510a9288545442010e076470baa385d11c2e68e1) (by decide +kernel)
private theorem c945 : Certified 945 990 := from_many 945 (readRules 45 0xe0b2165590b22c858d642c4b2161590b02c84029c022ae210d71082b89d95c2eaae174570b9ab85c95c2e2ae170570b2ab85915c2c6ae162570b0ab85815c2a8ae100a5008aa884354420aa276550baaa85d1542e6aa172550b8aa85c1542caaa164550b1aa8589542c2aa160550aa2a854d54201460) (by decide +kernel)
private theorem c990 : Certified 990 1035 := from_many 990 (readRules 45 0xecc6175630ba3185cd8c2e4c6171630b83185958c2c8c6163630b131840304022c2276610bab085d1842e6c2172610b8b085c1842cac2164610b1b08589842c2c2100a900aec885564429b221459108ac884364420b220d591066c883164411b2208591022c89d9642eab2174590b9ac85c9642e2b21) (by decide +kernel)
private theorem c1035 : Certified 1035 1080 := from_many 1035 (readRules 45 0xe2d61706b080648057a442ad2214e910a3489d9a42ead2174690b9b485c9a42e2d2170690b2b484031c02cce215e710ab388539c428ce2116713b3385d59c2e8ce173670b93385c59c2e0ce165670b233840314022ca276650bab285d1942e6ca172650b8b285c1942caca164650b1b284030c022c62) (by decide +kernel)
private theorem c1080 : Certified 1080 1125 := from_many 1080 (readRules 45 0xece6175730ba3985cdcc2e4e6100e100d788869c4433e22197110c788861c442ce2215f110ab88853c4428e2211f1108b88843c4420e220d71106788831c4411e2208711023889d9c42eae2174710b9b885c9c42e2e2100cb00d358859ac423d62116b108758841ac4ecd61756b0ba3585cdac2e4d61) (by decide +kernel)
private theorem c1125 : Certified 1125 1170 := from_many 1125 (readRules 45 0x32ea218f510c3a8859d442bea2157510a7a8851d4423ea211751087a8841d441aea20cf51063a8823d4410ea2047513b3a85d5d42e8ea17375080718071cc435e621a7310cf98865cc431e62187310b398857cc42ae6214f310a398847cc422e6210f3108398835cc419e620c73104798821cc408e62) (by decide +kernel)
private theorem c1170 : Certified 1170 1215 := from_many 1170 (readRules 45 0x22f2210f91083c8835e4419f220c791047c8821e4408f2276790babc84039c03aee21cf710e3b886bdc434ee219f710cbb8863dc430ee2167710afb8855dc429ee21477108fb8845dc421ee21077106bb8833dc418ee208f71043b8811dc4ecee175770ba3b840394039ea21c7510d7a8869d4433ea2) (by decide +kernel)
private theorem c1215 : Certified 1215 1260 := from_many 1215 (readRules 45 0x1d601e7b10efd8875ec439f621c7b10d7d8869ec433f62197b10c7d8861ec42cf6215fb10abd8853ec428f6211fb108bd8843ec420f620d7b1067d8831ec411f62087b1023d89d9ec201d201df910ebc8873e4438f221af910d3c8867e4432f2218f910c3c8859e442bf22157910a7c8851e4423f22) (by decide +kernel)
private theorem c1260 : Certified 1260 1305 := from_many 1260 (readRules 45 0xe0429002144388a6184530a22984114c188a6084530222980114bb08a5d4452e822973114b908a5c4452e022900ed00f7e8879f443bfa21d7d10e7e8871f4435fa21a7d10cfe8865f4431fa2187d10b3e8857f442afa214fd10a3e8847f4422fa210fd1083e8835f4419fa20c7d1047e8821f4408fa2) (by decide +kernel)
private theorem c1305 : Certified 1305 1350 := from_many 1305 (readRules 45 0x10c62985314c218a60cc530462981314c018a5d8c52ea62974314b998a5c8c52e2629703148021a21c8d30c46985234c211a60c8d30446981234c011a5d88d2ea46974234b991a5c88d2e2469702348020a21c8530c42985214c210a60c8530442981214c010a5d8852ea42974214b990a5c8852e2429) (by decide +kernel)
private theorem c1350 : Certified 1350 1395 := from_many 1350 (readRules 45 0x10482981414c020a5d9052ea82974414b9a0a5c9052e282970414b2a0a4019510e6a986354c29aa610d53066a982354c09aa600d52ec6a975354ba1aa5ccd52e46a971354b81aa4018d10e66986334c299a610cd30666982334c099a600cd2ec66975334ba19a5cccd2e466971334b819a4018510e629) (by decide +kernel)
private theorem c1395 : Certified 1395 1440 := from_many 1395 (readRules 45 0x10a8a984454c1a2a609153028a980454bb22a5d5152e88a973454b922a5c5152e08a965454b1a2a589152c28a960454a9a2a549152a28a9504548041a21d0d30c86985434c221a60d0d30486981434c021a5d90d2ea86974434b9a1a5c90d2e286970434b2a1a4020510e82986414c2a0a61105306829) (by decide +kernel)
private theorem c1440 : Certified 1440 1485 := from_many 1440 (readRules 45 0xe8a6973534b929a5c54d2e0a6965534b1a9a5894d2c2a69605348050a21d4530ca2985514c228a60d45304a2981514c028a5d9452eaa2974514b9a8a5c9452e2a29705148043a21d1d30c8e985474c223a60d1d3048e981474c023a5d91d2ea8e974474b9a3a5c91d2e28e9704748042a21d1530c8a9) (by decide +kernel)
private theorem c1485 : Certified 1485 1530 := from_many 1485 (readRules 45 0xe2b29705948053a21d5d30cae985574c22ba60d5d304ae981574c02ba5d95d2eaae974574b9aba5c95d2e2ae9705748052a21d5530caa985554c22aa60d55304aa981554c02aa5d9552eaaa974554b9aaa5c9552e2aa9705548051a21d4d30ca6985534c229a60d4d304a6981534c029a5d94d2eaa69) (by decide +kernel)
private theorem c1530 : Certified 1530 1575 := from_many 1530 (readRules 45 0x10ec6986634c2b1a6118d306c6982634c0b1a6018d2ecc6975634ba31a5cd8d2e4c6971634b831a4030510ec2986614c2b0a61185306c2982614c0b0a601852ecc2975614ba30a5cd852e4c2971614b830a402a510eb2986594c2aca61165306b2982594c0aca601652ecb2975594ba2ca5cd652e4b29) (by decide +kernel)
private theorem c1575 : Certified 1575 1620 := from_many 1575 (readRules 45 0x108d2983694c134a605a5300d2976694bab4a5d1a52e6d2972694b8b4a5c1a52018e887674c333a6159d308ce983674c133a6059d300ce976674bab3a5d19d2e6ce972674b8b3a5c19d2018a887654c332a61595308ca983654c132a60595300ca976654bab2a5d1952e6ca972654b8b2a5c195201868) (by decide +kernel)
private theorem c1620 : Certified 1620 1665 := from_many 1620 (readRules 45 0x108e6983734c139a605cd300e6976734bab9a5d1cd2e6e69727348070a21dc530ce2985714c238a60dc5304e2981714c038a5d9c52eae2974714b9b8a5c9c52e2e2900cb443b5a619ad30ad69846b4c1b5a609ad302d69806b4bb35a5d5ad2e8d69736b4b935a5c5ad2e0d6900c9443b4a619a530ad29) (by decide +kernel)
private theorem c1665 : Certified 1665 1710 := from_many 1665 (readRules 45 0x106f69827b4c0bda601ed2ecf6900e9443bca619e530af2984794c1bca609e5302f2980794bb3ca5d5e5201ce887774c33ba615dd308ee983774c13ba605dd300ee976774babba5d1dd201ca887754c33aa615d5308ea983754c13aa605d5300ea976754babaa5d1d52e6ea900e3443b9a619cd30ae69) (by decide +kernel)
private theorem c1710 : Certified 1710 1755 := from_many 1710 (readRules 45 0x2168878b4c345a4042510f12986894c2c4a4041d10f0e986874c2c3a6121d2020a887854c342a616153090a9838548081a21e0d30d06985834c241a60e0d3050690101443c0a61a0530b02984814c140a403b510efa9867d4c2bea611f5306fa9827d4c0bea601f5201d68877b4c33da615ed308f69) (by decide +kernel)
private theorem c1755 : Certified 1755 1800 := from_many 1755 (readRules 45 0x120b3180a784c2bc65d5e32caf195578ca2bc64d5e324af191578c82bc60296130ab196558ca2ac6028e130a7196538ca29c60286130a3196518ca28c6021e1010b098458c041c2610e30103098418c032c00996100c70026384030c01186100870024384020c01106100430082180087a0043510f1a9) (by decide +kernel)
private theorem c1800 : Certified 1800 1845 := from_many 1800 (readRules 45 0x12acf194678c9b3c6499e322cf190678c062c2619632ecb196658cab2c65196326cb192658c8b2c6419630187098638cbb1c6598e32ac7194638c9b1c6498e322c7190638c060c2618632ec3196618cab0c65186326c3192618c8b0c6418630153098598cbacc6596632ab3194598c9acc64966322b31) (by decide +kernel)
private theorem c1845 : Certified 1845 1890 := from_many 1845 (readRules 45 0x120eb180e384c39c65dce32ce7195738ca39c64dce324e7191738c839c60386130e3197718cb38c655c6328e3193718c938c645c6320e3180cb84c35c65dae32cd71956b8ca35c64dae324d71916b8c835c60326130d3197698cb34c655a6328d3193698c934c645a6320d3180c784c33c65d9e32ccf1) (by decide +kernel)
private theorem c1890 : Certified 1890 1935 := from_many 1890 (readRules 45 0x128fb1937d8c93ec645f6320fb1857d8c075c261ee32ef71967b8cabdc651ee326f71927b8c8bdc641ee301d3098798cbbcc659e632af3194798c9bcc649e6322f3190798c073c261de32eef196778cabbc651de326ef192778c8bbc641de301cb098758cbbac659d632aeb194758c9bac649d6322eb1) (by decide +kernel)
private theorem c1935 : Certified 1935 1980 := from_many 1935 (readRules 45 0x1020f098878cbc3c65a1e32b0f194878c9c3c64a1e3230f190878c082c2621632f0b196858cac2c652163270b192858c8c2c6421630207098838cbc1c65a0e32b07194838c9c1c64a0e32307190838c080c2620632f03196818cac0c6520632703192818c8c0c64206301db0987d8cbbec659f632afb1) (by decide +kernel)
private theorem c1980 : Certified 1980 2025 := from_many 1980 (readRules 45 0x12b23194918c9c8c64a46323231810f84c47c65e3e32d1f1958f8ca47c64e3e3251f1918f8c847c604361311b1978d8cb46c656363291b1938d8c946c646363211b1810b84c45c65e2e32d171958b8ca45c64e2e325171918b8c845c6042613113197898cb44c6562632913193898c944c64626321131) (by decide +kernel)
private theorem c2025 : Certified 2025 2070 := from_many 2025 (readRules 45 0x54400aa20044100198801cc400442006210008880144400813184097c2627e3025b0989d8cbcec604ae131371979b8cb4dc604a613133197998cb4cc656663024f097978cb4bc6565e3292f1812584c4ac65e5632b2b194958c9cac6048e13127197938cb49c6564e32927192938c090c2624632f231) (by decide +kernel)
private theorem c2070 : Certified 2070 2115 := from_many 2070 (readRules 45 0xfc408fe2042e10237081074408ba2044c1021d8811ec408542046a1020c88116440890204371023b881098408cc204151022a88111040866204731021108118840822204511021f8801fc4005c2006e1000e880174400982003b1003d8800a8400d4200191002c8801204006e2007710013080198400) (by decide +kernel)
private theorem c2115 : Certified 2115 2160 := from_many 2115 (readRules 45 0x16c848344245a212249091208486e424772121b1091d88484a4246521212109190848264245321209109148848824243f2023f9010b8808dc4043d2023e9010b0808d84041b2022d9011288083240459202241010dc808ee40426202331010d4808ea404242023210104c808a64044220208901144808) (by decide +kernel)
private theorem c2160 : Certified 2160 2205 := from_many 2160 (readRules 45 0x1444107e6447f3221f1911f8c887a6447d3221e1911f0c88566446b322151911a8c885264469322141911a0c882e644573220b191158c882a644553220a191150c888664442322209910f8c48746247a31222189104c487260444302211810fc848fe4243e2123f1090b4848da4242c2123610906c848) (by decide +kernel)
private theorem c2205 : Certified 2205 2250 := from_many 2205 (readRules 45 0x6c810b64084a2040c90216481090408372043b902098810cc408352043a902090810c8408132042990210881022408512041f8821fc4105c2086e1040e882174410982083b1043d8820a8410d4208191042c8821204106e20877104130821984102a20855104220820cc410e62082210431082044410) (by decide +kernel)
private theorem c2250 : Certified 2250 2295 := from_many 2250 (readRules 45 0x15cc108c608153042a982110c10266085330421182044c10a26083f2143f90a0f8850fc4282d2143690a0b0850d84281b2142d90a068850b4428492142410a0dc850ee428362143b10a094850ca428242143210a04c850a6428122142910a1048507e4087f204171021b88107a4087d204161021b0810) (by decide +kernel)
private theorem c2295 : Certified 2295 2340 := from_many 2295 (readRules 45 0x104c907e6287f3141f18a1f8c505a6286d3141618a1b0c50766287b3141d18a1e8c5052628693141418a1a0c502e628573140b18a158c508a628443140998a14cc5024628523142098a0fcc10fe6082e304371820f4c10fa6082c304361820ecc10f66082a304351820e4c10f2608283043418205cc10) (by decide +kernel)
private theorem c2340 : Certified 2340 2385 := from_many 2340 (readRules 45 0x1ec4185420c6a1060c8831644189020c371063b883098418cc20c151062a8831104186620c73106110831884182220c511061f9921fcc907c6487e3241e9921f4c90786487c324159921acc90546486a324149921a4c9050648683240b99215cc902c648563240a992154c90286485432421992108c90) (by decide +kernel)
private theorem c2385 : Certified 2385 2430 := from_many 2385 (readRules 45 0x1208586e42c772161290b1948584842c642160990b14c858a442c412161f9031fc8185c40c6e2061e9031f48185840c6c2060d90316c8189440c192062c9031208186e40c77206131031988186a40c75206121031908182640c42206089031448187e20c7f106170831b84183a20c5d106260830ec418) (by decide +kernel)
private theorem c2430 : Certified 2430 2475 := from_many 2430 (readRules 45 0x58c58ac62c453162218b04cc58a662c123162918b104c585c60c6e3061e9831f4c185860c6c3061d9831ecc185460c6a3061c9831e4c185060c683060b98315cc188c60c153062a983110c182660c5330621183044c18a260c3f2163f90b1f88585a42c6d2161610b1b08583642c5b2160d10b124858) (by decide +kernel)
private theorem c2475 : Certified 2475 2520 := from_many 2475 (readRules 45 0xfcc98fe64c3e3263f1930f4c98fa64c3c3263e1930acc98d664c2a326351930a4c98d264c283263419305cc98ae64c163262b193054c98aa64c143262a19310cc988464c413261f98b1fcc587c62c7e3161698b1b4c585862c6c3161d98b1ecc587462c7a3161498b1a4c585062c683160b98b15cc58) (by decide +kernel)
private theorem c2520 : Certified 2520 2565 := from_many 2520 (readRules 45 0x48c60a463041318171840f4c20586106c3081d9841ecc20d4610393083c9840a0c20d0610173082b984118c20886101330829984108c2022610513081f10c1f88605a4306d2181610c12486090430122182910c1048607e4102e2082510412082026410422083f884130420762107b10824084110420) (by decide +kernel)
private theorem c2565 : Certified 2565 2610 := from_many 2565 (readRules 45 0xf4ca0fa6503c3283e1940acca0d66502a328149941a4ca050650683280b99415cca02c650563282a994050ca0a86504332821194104ca07e6307f3181f18c1f8c605a6306d3181618c1b0c60766307b3181d18c1e8c6052630693181418c1a0c602e630573180b18c158c608a630443180998c14cc60) (by decide +kernel)
private theorem c2610 : Certified 2610 2655 := from_many 2610 (readRules 45 0x54f010a580252c00a9602147002a380850c012860110f0108580441c022060acca8526546832a0a995108ca8826544531a2218d104c685c6144630a0a985110c28846144821a3b10d194868484345221a2090d120828484146420a211050448285c2144810a0a8851104287e6507f3281f1941f8ca0) (by decide +kernel)
private theorem c2655 : Certified 2655 2700 := from_many 2655 (readRules 45 0x60b0110380481c00c0e022030ef0185780c1ac06056030490180480c18c0619dcf00ae782473c0139e085cf002e787772c1ab960d1cb006e580272c10b96005cb0eee380571c1238e011c7002e380870c1ab86091c3066e180270c18b860098f002c780262c00b1600587010c180260c0229e0094f0) (by decide +kernel)
private theorem c2700 : Certified 2700 2745 := from_many 2700 (readRules 45 0x16470492380491c19c8e04e470652381291c10c8e0064707f2181f90c374861f6430bb2180c90c3dc8616e430152183990c0cc86022430ef2185790c034860d64302b2180490c19c8608a430052183190c08c8619e0f04b0780583c1241e0120f0030780882c3bc1615e0b06b0581582c1a4160860b0) (by decide +kernel)
private theorem c2745 : Certified 2745 2790 := from_many 2745 (readRules 45 0x164f0092782393c01c9e08a4f0052782193c00c9e0fe4b0fd2585e92c3ec961764b0792586b92c054960264b0112587792c2bc960da4b02d2583592c0ac960d24b0292580392c014960864b0032583f91c0fc8e1fa470bd2386d91c0648e16e470752381a91c04c8e022470ef2385791c1b48e05a470) (by decide +kernel)
private theorem c2790 : Certified 2790 2835 := from_many 2790 (readRules 45 0x1a900894804394023ca01065008b2804484021ba011dd0082e80457402132011990088c804354023aa01055008aa8044440219a011cd008268045340211201189008848043140238a01045008a28043f93c3f49e17a4f0fb2785d93c1e49e1ee4f0b72783a93c1cc9e0e24f0312786793c0349e0964f0) (by decide +kernel)
private theorem c2835 : Certified 2835 2880 := from_many 2835 (readRules 45 0x169048528246941224a091210486e824774120ba0915d0486c824764120b2091590484a8246541222a09111048668247341209a0914d048648247241209209149048428246141220a090fd008fe8041f4022fa010b9008dc8044e4021ea011f50083a8045d402262010ed008f68041b4022da010a9008) (by decide +kernel)
private theorem c2880 : Certified 2880 2925 := from_many 2880 (readRules 45 0x1a508892844484221ba111dd0882e844574221b2111d90882c844564221aa111d50882a844554220a211151088468446342221a11089088c48444242210a11185088828443f4123fa0907d048be8243e4123f209079048bc8242d41236a09135048988243b4123da0906d048b68243a4123d209069048) (by decide +kernel)
private theorem c2925 : Certified 2925 2970 := from_many 2925 (readRules 45 0x15d0104c80866404232020d5010ea808154042aa02111010668087340409a0214d0104480862404212020c5010e28081140428a020e90c8888644243220a190fd088fe8441f4222fa110f9088fc8441e4222f2110f5088fa8441d4222ea11071088b88442b42235a1112d088548446a422252110a5088) (by decide +kernel)
private theorem c2970 : Certified 2970 3015 := from_many 2970 (readRules 45 0x1d90502c8285641412a0a1950508a8284441419a0a1cd05026828534141920a1c9050248285241410a0a185050828283f4043fa0207d010be8082e404372021390107a8087d4040ea02175010988083b4043da0206d010b68082a4043520212901072808794040ca0216501090808374043ba0205d010) (by decide +kernel)
private theorem c3015 : Certified 3015 3060 := from_many 3015 (readRules 45 0x1590906a848754240aa12155090288485442411a1218d090868482242431212109090428486142420a120fd050fe8281f4142fa0a0f9050fc8281e4142f20a0b5050da8284d4142620a0ed050f68281b4142da0a0e9050f48281a4142d20a0a5050d2828494142420a0dd050ee828174142ba0a0d9050) (by decide +kernel)
private theorem c3060 : Certified 3060 3105 := from_many 3060 (readRules 45 0x1190d04a8686543422a1a1110d0468686343421a1a0890d0c48684243410a1a1850d0828683f4243fa1207d090be8483e4243f212079090bc8483d4243ea12075090ba8481c4242e2120ad090d68484b424152121a9090948482942434a1212509090848374243ba1205d090ae848364243b212059090) (by decide +kernel)
private theorem c3105 : Certified 3105 3150 := from_many 3105 (readRules 45 0x11141066a087350409a8214d41044a0862504212820c5410e2a081150428a820fd0d0fe8681f4342fa1a0f90d0fc8681e4342f21a0f50d0fa8681d4342ea1a0710d0b88683b4343da1a06d0d0b68683a4343d21a0690d0b4868394343ca1a0650d0b2868184342c21a09d0d0ce868474341321a1990d0) (by decide +kernel)
private theorem c3150 : Certified 3150 3195 := from_many 3150 (readRules 45 0x14945042a286151420a8a0fd410fea081f5042fa820b9410dca084e5041ea821f54103aa085d504162821b141098a083b5043da8206d410b6a082a5043528212941072a08795040ca8216541050a0868504242820dd410eea08175042ba82099410cca08465041aa821d54102aa085550412282191410) (by decide +kernel)
private theorem c3195 : Certified 3195 3240 := from_many 3195 (readRules 45 0xf9450fca281e5142f28a0b5450daa284d5141628a1b145098a283b5143da8a06d450b6a283a5143d28a069450b4a282951434a8a12545050a28685142428a0dd450eea28175142ba8a0d9450eca28165142b28a095450caa28455141228a19145088a283351439a8a04d450a6a28325143928a049450) (by decide +kernel)
private theorem c3240 : Certified 3240 3285 := from_many 3240 (readRules 45 0xf1490f8a481c5242e2920ad490d6a484b524152921a949094a482952434a9212549050a4868524242920dd490eea48175242ba920d9490eca48165242b2920d5490eaa48155242aa920d1490e8a48145242a29208d490c6a48435241129218949084a482152430a921054907ea287f5140fa8a17d450) (by decide +kernel)
private theorem c3285 : Certified 3285 3330 := from_many 3285 (readRules 45 0xe94d0f4a681a5342d29a0e54d0f2a68195342ca9a0e14d0f0a68185342c29a09d4d0cea68475341329a1994d08ca682553432a9a1154d048a68645342229a08d4d0c6a68435341129a1894d084a682153430a9a1054d07ea487f5240fa9217d4907ca487e5240f2921794907aa487d5240ea92175490) (by decide +kernel)
private theorem c3330 : Certified 3330 3375 := from_many 3330 (readRules 45 0x1650189080c374063ba0305d018ae80c26406332031190186a80c754060aa031550188880c3340639a0304d018a680c22406312031090186280c7140608a031450187ea687f5340fa9a17d4d07ca687e5340f29a1794d07aa687d5340ea9a1754d078a687c5340e29a1714d076a687b5340da9a16d4d0) (by decide +kernel)
private theorem c3375 : Certified 3375 3420 := from_many 3375 (readRules 45 0xdd058ee82c174162ba0b0d9058ec82c164162b20b095058ca82c454162220b0cd058e682c1341629a0b0c9058e482c124162920b085058c282c414161fa031fd0183e80c5f406172031b90189c80c3d4063ea03075018ba80c4c4061da031ed0183680c5b406152031a90189480c394063ca03065018) (by decide +kernel)
private theorem c3420 : Certified 3420 3465 := from_many 3420 (readRules 45 0x5d098ae84c364263b213059098ac84c354263aa13055098aa84c144262a21308d098c684c43426112131890988484c2142630a131050987e82c7f4160fa0b17d0587c82c7e4160f20b1790585a82c6d41626a0b1310587682c7b4160da0b16d0587482c7a4160d20b1690585282c6941624a0b121058) (by decide +kernel)
private theorem c3465 : Certified 3465 3510 := from_many 3465 (readRules 45 0x9d0d8ce86c474361321b1990d88c86c2543632a1b1150d88886c2343631a1b10d0d84486c624362121b0850d8c286c414361fa131fd0983e84c5f4261f2131f90983c84c5e4261ea131f50983a84c5d4260e2131710985684c6b42625a130a9098d484c4a42614a131a50989284c484261ba131dd098) (by decide +kernel)
private theorem c3510 : Certified 3510 3555 := from_many 3510 (readRules 45 0x1d54182aa0c555061228319141888a0c3350639a8304d418a6a0c225063128310941862a0c7150608a831454187e86c7f4360fa1b17d0d87c86c7e4360f21b1790d87a86c7d4360ea1b1750d83886c5c4361da1b1ed0d83686c5b4361d21b1e90d83486c5a4361ca1b1e50d83286c594360c21b1610d8) (by decide +kernel)
private theorem c3555 : Certified 3555 3600 := from_many 3555 (readRules 45 0x4d458a6a2c325163928b049458a4a2c2151630a8b1054587ea0c7f5060fa8317d4185ca0c6e506272830f5418faa0c1d5062ea830b1418d8a0c4c5061da831ed41836a0c5b506152831a941894a0c395063ca83065418b2a0c28506342831214186ea0c775060ba8315d4184ca0c66506232830d5418) (by decide +kernel)
private theorem c3600 : Certified 3600 3645 := from_many 3600 (readRules 45 0x1054987ea2c7f5160fa8b17d4587ca2c7e5160f28b1794585aa2c6d51626a8b0b1458d8a2c4c5161da8b1ed45836a2c5b5161d28b1e945834a2c5a51614a8b1a545892a2c285163428b1214586ea2c775160ba8b15d4586ca2c765160b28b1594584aa2c6551622a8b091458c8a2c4451619a8b1cd458) (by decide +kernel)
private theorem c3645 : Certified 3645 3690 := from_many 3645 (readRules 45 0x1794987aa4c7d5260ea9317549878a4c7c5260e29317149856a4c6b52625a930a9498d4a4c4a52614a931a549892a4c28526342931214986ea4c775260ba9315d4986ca4c765260b2931594986aa4c755260aa9315549868a4c745260a29315149846a4c6352621a93089498c4a4c4252610a93185498) (by decide +kernel)
private theorem c3690 : Certified 3690 3735 := from_many 3690 (readRules 45 0x1714d876a6c7b5360da9b16d4d874a6c7a5360d29b1694d872a6c795360ca9b1654d870a6c785360c29b1614d84ea6c6753623a9b0994d8cca6c4653612a9b1954d88aa6c245363229b1114d846a6c6353621a9b0894d8c4a6c4253610a9b1854d882a6c3f5263fa9307d498bea4c3e5263f293079498) (by decide +kernel)
private theorem c3735 : Certified 3735 3780 := from_many 3735 (readRules 45 0x65818b2c0c28606343031218186ec0c776060bb0315d8184cc0c66606233030d5818eac0c156062ab03091818c8c0c4460619b031cd81826c0c536061130318981884c0c3160638b03045818a2c0c3f5363fa9b07d4d8bea6c3e5363f29b0794d8bca6c3d5363ea9b0754d8baa6c3c5363e29b0714d8) (by decide +kernel)
private theorem c3780 : Certified 3780 3825 := from_many 3780 (readRules 45 0x15d8586cc2c766160b30b1598584ac2c6561622b0b091858c8c2c4461619b0b1cd85826c2c536161930b1c985824c2c5261610b0b18585882c2c3f6063fb0307d818bec0c2e606373031398187ac0c7d6060eb0317581858c0c6c606263030ed818f6c0c1b6062db030a9818d4c0c4a6061cb031e5818) (by decide +kernel)
private theorem c3825 : Certified 3825 3870 := from_many 3825 (readRules 45 0x15589868c4c746260a31315189846c4c6362621b13089898c4c4c4262610b1318589882c4c3f6163fb0b07d858bec2c3e6163f30b079858bcc2c2d61636b0b13585858c2c6c6162630b0ed858f6c2c1b6162db0b0e9858f4c2c1a6162d30b0a5858d2c2c496161430b1a185890c2c376163bb0b05d858) (by decide +kernel)
private theorem c3870 : Certified 3870 3915 := from_many 3870 (readRules 45 0x898d8c4c6c4263610b1b1858d882c6c3f6263fb1307d898bec4c3e6263f313079898bcc4c3d6263eb13075898bac4c3c6263e313071898b8c4c2b62635b1312d89854c4c6a626253130a5898d2c4c49626143131a189890c4c376263bb1305d898aec4c366263b313059898acc4c356263ab13055898) (by decide +kernel)
private theorem c3915 : Certified 3915 3960 := from_many 3915 (readRules 45 0x7d8d8bec6c3e6363f31b0798d8bcc6c3d6363eb1b0758d8bac6c3c6363e31b0718d8b8c6c3b6363db1b06d8d8b6c6c3a6363d31b0698d8b4c6c396363cb1b0658d8b2c6c386363c31b0618d8b0c6c2763633b1b11d8d84cc6c666362331b0958d8cac6c456361231b1918d888c6c2363631b1b10d8d8) (by decide +kernel)
private theorem c3960 : Certified 3960 4005 := from_many 3960 (readRules 45 0x1710a09085043428212140b5060da8304d4182620c06d060b68302941834a0c125060908304441809a0c14d060428306141820a0c1390207a8105d408262041ed020368105b4083520412902072810794080ca041650209081035408222040cd0202681053408212041c502022810514081fb1b1fd8d8) (by decide +kernel)
private theorem c4005 : Certified 4005 4050 := from_many 4005 (readRules 45 0x14d42044a1062508212840c5420e2a101150828a8407d0e0be8701e4381ea1c1f50e03a8705d4380e21c1710e0768707b4380da1c16d0e0748707a4381ca1c1e50e032870594380c21c1610e08e8702643812a1c1150e0888702343831a1c10d0e044870624382121c1850e0828707f4281f2140790a0) (by decide +kernel)
private theorem c4050 : Certified 4050 4095 := from_many 4050 (readRules 45 0xfd420fea101f5082fa840b9420dca104e5081ea841f54203aa105d508162841b142098a103b5083da8406d420b6a102a5083528412942072a10795080ca8416542050a1068508242840dd420eea10175082ba84099420cca10465081aa841d54202aa10555081228419142088a103350839a8404d420) (by decide +kernel)
private theorem c4095 : Certified 4095 4140 := from_many 4095 (readRules 45 0xb5460daa304d5181628c1b146098a303b5183da8c06d460b6a303a5183d28c069460b4a302951834a8c12546050a30685182428c0dd460eea30175182ba8c0d9460eca30165182b28c095460caa30455181228c19146088a303351839a8c04d460a6a30325183928c049460a4a302151830a8c105460) (by decide +kernel)
private theorem c4140 : Certified 4140 4185 := from_many 4140 (readRules 45 0xad4a0d6a504b528152941a94a094a502952834a941254a050a5068528242940dd4a0eea50175282ba940d94a0eca50165282b2940d54a0eaa50155282aa940d14a0e8a50145282a29408d4a0c6a5043528112941894a084a502152830a941054a07ea307f5180fa8c17d4607ca307e5180f28c179460) (by decide +kernel)
private theorem c4185 : Certified 4185 4230 := from_many 4185 (readRules 45 0xe54e0f2a70195382ca9c0e14e0f0a70185382c29c09d4e0cea70475381329c1994e08ca702553832a9c1154e048a70645382229c08d4e0c6a70435381129c1894e084a702153830a9c1054e07ea507f5280fa9417d4a07ca507e5280f2941794a07aa507d5280ea941754a078a507c5280e2941714a0) (by decide +kernel)
private theorem c4230 : Certified 4230 4275 := from_many 4230 (readRules 45 0x99820ccc10466081ab041d58202ac10556081230419182088c103360839b0404d820a6c10226083130410982062c107160808b041458207ea707f5380fa9c17d4e07ca707e5380f29c1794e07aa707d5380ea9c1754e078a707c5380e29c1714e076a707b5380da9c16d4e074a707a5380d29c1694e0) (by decide +kernel)
private theorem c4275 : Certified 4275 4320 := from_many 4275 (readRules 45 0x19186088c303361839b0c04d860a6c30326183930c049860a4c302161830b0c1058607ec107f6080fb0417d8205cc106e608273040f5820fac101d6082eb040b1820d8c104c6081db041ed82036c105b608153041a982094c10396083cb04065820b2c1028608343041218206ec10776080bb0415d820) (by decide +kernel)
private theorem c4320 : Certified 4320 4365 := from_many 4320 (readRules 45 0x1898a084c502162830b141058a07ec307f6180fb0c17d8607cc307e6180f30c1798605ac306d61826b0c0b1860d8c304c6181db0c1ed86036c305b6181d30c1e986034c305a61814b0c1a586092c30286183430c1218606ec30776180bb0c15d8606cc30766180b30c1598604ac306561822b0c091860) (by decide +kernel)
private theorem c4365 : Certified 4365 4410 := from_many 4365 (readRules 45 0x17d8a07cc507e6280f3141798a07ac507d6280eb141758a078c507c6280e3141718a056c506b62825b140a98a0d4c504a62814b141a58a092c5028628343141218a06ec50776280bb1415d8a06cc50766280b3141598a06ac50756280ab141558a068c50746280a3141518a046c506362821b140898a0) (by decide +kernel)
private theorem c4410 : Certified 4410 4455 := from_many 4410 (readRules 45 0x1758e078c707c6380e31c1718e076c707b6380db1c16d8e074c707a6380d31c1698e072c70796380cb1c1658e070c70786380c31c1618e04ec706763823b1c0998e0ccc704663812b1c1958e08ac70246383231c1118e046c706363821b1c0898e0c4c704263810b1c1858e082c703f6283fb1407d8a0) (by decide +kernel)
private theorem c4455 : Certified 4455 4500 := from_many 4455 (readRules 45 0x1a9c2094e10397083cb84065c20b2e102870834384121c206ee10777080bb8415dc204ce1066708233840d5c20eae10157082ab84091c20c8e104470819b841cdc2026e105370811384189c2084e103170838b84045c20a2e103f6383fb1c07d8e0bec703e6383f31c0798e0bcc703d6383eb1c0758e0) (by decide +kernel)
private theorem c4500 : Certified 4500 4545 := from_many 4500 (readRules 45 0x121c606ee30777180bb8c15dc606ce30767180b38c159c604ae306571822b8c091c60c8e304471819b8c1cdc6026e30537181938c1c9c6024e305271810b8c185c6082e303f7083fb8407dc20bee102e70837384139c207ae107d7080eb84175c2058e106c708263840edc20f6e101b7082db840a9c20) (by decide +kernel)
private theorem c4545 : Certified 4545 4590 := from_many 4545 (readRules 45 0x159ca06ae50757280ab94155ca068e50747280a394151ca046e506372821b94089ca0c4e504272810b94185ca082e503f7183fb8c07dc60bee303e7183f38c079c60bce302d71836b8c135c6058e306c7182638c0edc60f6e301b7182db8c0e9c60f4e301a7182d38c0a5c60d2e30497181438c1a1c60) (by decide +kernel)
private theorem c4590 : Certified 4590 4635 := from_many 4590 (readRules 45 0x111ce046e706373821b9c089ce0c4e704273810b9c185ce082e703f7283fb9407dca0bee503e7283f394079ca0bce503d7283eb94075ca0bae503c7283e394071ca0b8e502b72835b9412dca054e506a728253940a5ca0d2e5049728143941a1ca090e50377283bb9405dca0aee50367283b394059ca0) (by decide +kernel)
private theorem c4635 : Certified 4635 4680 := from_many 4635 (readRules 45 0x155028888143f7383fb9c07dce0bee703e7383f39c079ce0bce703d7383eb9c075ce0bae703c7383e39c071ce0b8e703b7383db9c06dce0b6e703a7383d39c069ce0b4e70397383cb9c065ce0b2e70387383c39c061ce0b0e702773833b9c11dce04ce70667382339c095ce0cae70457381239c191ce0) (by decide +kernel)
private theorem c4680 : Certified 4680 4725 := from_many 4680 (readRules 45 0x1058e884c544162a09b0d14986882c344260a08b051094e882a744852a212951054a890a344451a09a8d14946882a344850a2228510942822a143d43a32a1d1150e8888743d42a0ea151210a8ea8545542a0a2151510a8c68544342a20a150b5068908346541a22a0d1110687a8141d40a242051d5028) (by decide +kernel)
private theorem c4725 : Certified 4725 4770 := from_many 4725 (readRules 45 0x75c28bae142c70a36385131c2876e147b70a0db8516dc2854e146a70a253850e5c28f2e141970a2cb850a1c28d0e144870a1bb851ddc282ee145770a13385199c288ce143570a3ab85055c28aae142470a32385111c2866e147370a09b8514dc2844e146270a213850c5c28e2e141170a28b851098e8) (by decide +kernel)
private theorem c4770 : Certified 4770 4815 := from_many 4770 (readRules 45 0x16dc6874e347a71a0d38d169c6852e346971a24b8d0a1c68d0e344871a1bb8d1ddc682ee345771a1b38d1d9c682ce345671a12b8d195c688ae342471a3238d111c6866e347371a09b8d14dc6864e347271a0938d149c6842e346171a20b8d0fdc28fee141f70a2fb850b9c28dce144e70a1eb851f5c28) (by decide +kernel)
private theorem c4815 : Certified 4815 4860 := from_many 4815 (readRules 45 0xa1ca8d0e544872a1bb951ddca82ee545772a1b3951d9ca82ce545672a1ab951d5ca82ae545572a1a3951d1ca828e545472a11b9518dca886e542272a31395109ca842e546172a20b950fdc68fee341f71a2fb8d0f9c68fce341e71a2f38d0b5c68dae344d71a1638d1b1c6898e343b71a3db8d06dc68) (by decide +kernel)
private theorem c4860 : Certified 4860 4905 := from_many 4860 (readRules 45 0x19dce88ee742673a3339d119ce84ae746573a22b9d091ce8c8e744473a11b9d18dce886e742273a3139d109ce842e746173a20b9d0fdca8fee541f72a2fb950f9ca8fce541e72a2f3950f5ca8fae541d72a2eb950f1ca8f8e541c72a2e3950adca8d6e544b72a153951a9ca894e542972a34b95125ca8) (by decide +kernel)
private theorem c4905 : Certified 4905 4950 := from_many 4905 (readRules 45 0x112028670147380a09c0514e028450146280a214050c6028e30141180a28c050fdce8fee741f73a2fb9d0f9ce8fce741e73a2f39d0f5ce8fae741d73a2eb9d0f1ce8f8e741c73a2e39d0edce8f6e741b73a2db9d0e9ce8f4e741a73a2d39d0e5ce8f2e741973a2cb9d0e1ce8f0e741873a2c39d09dce8) (by decide +kernel)
private theorem c4950 : Certified 4950 4995 := from_many 4950 (readRules 45 0x14a068430346181a20c0d0fe028ff0141f80a2fc050ba028dd0144e80a1ec051f60283b0145d80a164051b2028990143b80a3dc0506e028b70142a80a3540512a028730147980a0cc05166028510146880a244050de028ef0141780a2bc0509a028cd0144680a1ac051d60282b0145580a12405192028) (by decide +kernel)
private theorem c4995 : Certified 4995 5040 := from_many 4995 (readRules 45 0xfa068fd0341e81a2f40d0b6068db0344d81a1640d1b2068990343b81a3dc0d06e068b70343a81a3d40d06a068b50342981a34c0d126068510346881a2440d0de068ef0341781a2bc0d0da068ed0341681a2b40d096068cb0344581a1240d192068890343381a39c0d04e068a70343281a3940d04a068) (by decide +kernel)
private theorem c5040 : Certified 5040 5085 := from_many 5040 (readRules 45 0xf20a8f90541c82a2e4150ae0a8d70544b82a154151aa0a8950542982a34c151260a8510546882a244150de0a8ef0541782a2bc150da0a8ed0541682a2b4150d60a8eb0541582a2ac150d20a8e90541482a2a41508e0a8c70544382a1141518a0a8850542182a30c151060a87f0347f81a0fc0d17e068) (by decide +kernel)
private theorem c5085 : Certified 5085 5130 := from_many 5085 (readRules 45 0xea0e8f50741a83a2d41d0e60e8f30741983a2cc1d0e20e8f10741883a2c41d09e0e8cf0744783a1341d19a0e88d0742583a32c1d1160e8490746483a2241d08e0e8c70744383a1141d18a0e8850742183a30c1d1060e87f0547f82a0fc1517e0a87d0547e82a0f41517a0a87b0547d82a0ec151760a8) (by decide +kernel)
private theorem c5130 : Certified 5130 5175 := from_many 5130 (readRules 45 0xd9d306ae982474c023a60cdd3006e980274c00ba602197004cb80165c3bb2619d9306cc980464c0132600593010a987754c33aa60d553008a980254c08aa60055307f0747f83a0fc1d17e0e87d0747e83a0f41d17a0e87b0747d83a0ec1d1760e8790747c83a0e41d1720e8770747b83a0dc1d16e0e8) (by decide +kernel)
private theorem c5175 : Certified 5175 5220 := from_many 5175 (readRules 45 0x92530092983394c09ca600e530652981294c014a60c6530232980194c2bc3e0d61f0690f81487c0243e0061f0110d80186c0442e15e170cf0b80585c1a42e052170070b80285c10c2e006170110987784c2bc2600ddb004ed82176c00bb6021d7008eb80375c013ae085d7002eb80874c3bba619dd30) (by decide +kernel)
private theorem c5220 : Certified 5220 5265 := from_many 5220 (readRules 45 0x16570692b81495c024ae0ce570272b82395c01cae0ca570252b82295c014ae0c6570232b82195c00cae0fe5303f2980f94c3f4a617a530dd2987d94c2eca61b6530192985b94c35ca60ea530352980a94c1cca6066530132982894c044a61de530af2986794c1b4a605a5300d2983594c0aca6016530) (by decide +kernel)
private theorem c5265 : Certified 5265 5310 := from_many 5265 (readRules 45 0x8e5b0072d83296c094b608a5b0052d83196c08cb60865b0032d83f95c0fcae03e570fd2b85e95c374ae1f6570bb2b86d95c1e4ae072570592b80c95c3dcae16e570d72b83a95c0d4ae02a570732b81995c04cae0e2570312b82895c044ae1de570af2b86795c1b4ae05a5700d2b83595c0acae096570) (by decide +kernel)
private theorem c5310 : Certified 5310 5355 := from_many 5310 (readRules 45 0x7e5b05f2d80f96c3f4b617a5b0dd2d87d96c2ecb61b65b0792d81c96c164b60325b0f72d85b96c35cb60ea5b0352d82a96c054b60e65b0332d82996c04cb60e25b0312d82896c044b61de5b0af2d86796c1b4b605a5b04d2d80696c1acb60565b04b2d80596c1a4b60525b0492d80496c19cb604e5b0) (by decide +kernel)
private theorem c5355 : Certified 5355 5400 := from_many 5355 (readRules 45 0xb25f0192f87b97c2dcbe1ae5f0752f81a97c154be02a5f0732f81997c14cbe0265f0712f81897c144be0225f0ef2f85797c33cbe0da5f02d2f82697c034be0d65f02b2f82597c02cbe0d25f0292f82497c024be0ce5f0272f82397c01cbe0ca5f0252f82297c014be0c65f0232f82197c00cbe0fe5b0) (by decide +kernel)
private theorem c5400 : Certified 5400 5445 := from_many 5400 (readRules 45 0xa6630133183898c0c4c60a2630113187798c2bcc619e6306d3181698c134c601a6306b3181598c12cc6016630693181498c124c6012630673181398c11cc600e630653181298c114c600a630633181198c10cc60066307f2f81f97c17cbe03e5f0fd2f85e97c374be1f65f0bb2f86d97c1e4be0725f0) (by decide +kernel)
private theorem c5445 : Certified 5445 5490 := from_many 5445 (readRules 45 0x105510000b98003cc007e60002b00195800aac00046003230015180006c006360029b00009800c4c005260000b00185800a2c000060030300141bf98c0fcc60be6301f3187e98c2f4c61ba630fb3185d98c36cc60f2630393182c98c064c61ee630b73186b98c1d4c606a630553180a98c1ccc6066630) (by decide +kernel)
private theorem c5490 : Certified 5490 5535 := from_many 5490 (readRules 45 0x1a151090a88375443baa205d510aea882754433aa211d5106ca88765440b2a21595104ca8866544232a20d5510eaa88155442aaa2095510caa8845544122a219151088a883354439aa204d510a6a882354431aa210d51064a8872544092a2149510c4a884254418aa21c551022a885154410aa2185510) (by decide +kernel)
private theorem c5535 : Certified 5535 5580 := from_many 5535 (readRules 45 0x1fd5103ea885f54417aa21bd5109ea883e5443f2a2079510bca882e544372a21395107aa887d5440eaa21755105aa886d54426aa20b1510d8a884c5441daa21ed51036a885b54415aa21ad51096a883a5443d2a2069510b4a882a544352a212951072a88795440caa216551052a886954424aa20a1510) (by decide +kernel)
private theorem c5580 : Certified 5580 5625 := from_many 5580 (readRules 45 0x1dd5182ea8c5754613aa319d5188ea8c365463b2a3059518aca8c26546332a31195186aa8c755460aaa31555184aa8c6554622aa3091518c8a8c4454619aa31cd51826a8c5354611aa318d51886a8c32546392a3049518a4a8c22546312a310951862a8c7154608aa314551842a8c6154620aa30fd510) (by decide +kernel)
private theorem c5625 : Certified 5625 5670 := from_many 5625 (readRules 45 0xbd518dea8c4f5461f2a31f95183ca8c5e546172a31b95189ca8c3d5463eaa3075518baa8c2d54636aa313551858a8c6c546262a30ed518f6a8c1b5462daa30ad518d6a8c4b5461d2a31e951834a8c5a546152a31a951894a8c395463caa3065518b2a8c2954634aa312551850a8c68546242a30dd518) (by decide +kernel)
private theorem c5670 : Certified 5670 5715 := from_many 5670 (readRules 45 0x9d918cec8c476461b3231d99182cc8c56646133231999188cc8c356463ab23055918aac8c2564632b2311591848c8c64646223230cd918e6c8c1364629b2308d918c6c8c43646193231c991824c8c526461132318991884c8c3164638b23045918a2c8c2164630b231059187ea8c7f5460faa317d518) (by decide +kernel)
private theorem c5715 : Certified 5715 5760 := from_many 5715 (readRules 45 0xf9918fcc8c1e6462f3230b9918dcc8c4e6461eb231f59183ac8c5d64616b231b59189ac8c2c6463632313191876c8c7b6460db2316d91856c8c6b64625b230e9918f4c8c1a6462d3230a9918d4c8c4a6461cb231e591832c8c5964614b231a591892c8c28646343231219186ec8c776460bb2315d918) (by decide +kernel)
private theorem c5760 : Certified 5760 5805 := from_many 5760 (readRules 45 0x99958cccac466561ab2b1d59582acac5565612b2b1959588acac346563a32b051958a8cac246563232b11195866cac7365609b2b14d95846cac6365621b2b0c9958e4cac126562932b089958c4cac4265618b2b1c595822cac5165610b2b18595882cac3f6463fb2307d918bec8c2f64637b2313d918) (by decide +kernel)
private theorem c5805 : Certified 5805 5850 := from_many 5805 (readRules 45 0x1f195838cac5c6561632b1b195898cac3b6563db2b06d958b6cac2b65635b2b12d95874cac7a6560d32b16995854cac6a6562532b0e5958f2cac196562cb2b0a5958d2cac496561c32b1e195830cac586561432b1a195890cac376563bb2b05d958aecac2765633b2b11d9586ccac766560b32b159958) (by decide +kernel)
private theorem c5850 : Certified 5850 5895 := from_many 5850 (readRules 45 0x19152088a903354839aa404d520a6a902354831aa410d52064a9072548092a414952044a9062548212a40c5520e2a901154828aa4085520c2a90415481fb2b1fd9583ecac5f65617b2b1bd9589ecac3e6563f32b079958bccac2e6563732b1399587acac7d6560eb2b1759585acac6d65626b2b0f1958) (by decide +kernel)
private theorem c5895 : Certified 5895 5940 := from_many 5895 (readRules 45 0x1ed52036a905b54815aa41ad52096a903a5483d2a4069520b4a902a548352a412952072a90795480caa416552052a906954824aa40a1520d0a90485481baa41dd5202ea905754813aa419d5208ea90365483b2a4059520aca9026548332a41195206aa90755480aaa41555204aa906554822aa4091520) (by decide +kernel)
private theorem c5940 : Certified 5940 5985 := from_many 5940 (readRules 45 0x1cd92026c905364811b2418d92086c903264839324049920a4c90226483132410992062c907164808b2414592042c906164820b240fd520fea901f5482faa40bd520dea904f5481f2a41f95203ca905e548172a41b95209ca903d5483eaa4075520baa902d54836aa413552058a906c548262a40ed520) (by decide +kernel)
private theorem c5985 : Certified 5985 6030 := from_many 5985 (readRules 45 0xad920d6c904b6481d3241e992034c905a648153241a992094c90396483cb24065920b2c902964834b2412592050c9068648243240dd920eec90176482bb2409d920cec90476481b3241d99202cc9056648133241999208cc90356483ab24055920aac902564832b2411592048c9064648223240cd920) (by decide +kernel)
private theorem c6030 : Certified 6030 6075 := from_many 6030 (readRules 45 0x8d960c6cb0436581932c1c996024cb0526581132c18996084cb03165838b2c045960a2cb02165830b2c1059607ec907f6480fb2417d9205ec906f64827b240f9920fcc901e6482f3240b9920dcc904e6481eb241f59203ac905d64816b241b59209ac902c6483632413192076c907b6480db2416d920) (by decide +kernel)
private theorem c6075 : Certified 6075 6120 := from_many 6075 (readRules 45 0x1e596032cb05965814b2c1a596092cb0386583c32c061960b0cb0286583432c1219606ecb0776580bb2c15d9604ecb06765823b2c0d9960eccb0166582b32c099960cccb0466581ab2c1d59602acb05565812b2c1959608acb0346583a32c051960a8cb0246583232c11196066cb07365809b2c14d960) (by decide +kernel)
private theorem c6120 : Certified 6120 6165 := from_many 6120 (readRules 45 0x185d2082e903f6583fb2c07d960becb02f65837b2c13d9607ccb07e6580f32c1799605ccb06e6582732c0f5960facb01d6582eb2c0b5960dacb04d6581e32c1f196038cb05c6581632c1b196098cb03b6583db2c06d960b6cb02b65835b2c12d96074cb07a6580d32c16996054cb06a6582532c0e5960) (by decide +kernel)
private theorem c6165 : Certified 6165 6210 := from_many 6165 (readRules 45 0x1a1d2090e90377483bba405dd20aee902774833ba411dd206ce90767480b3a4159d204ce9066748233a40d5d20eae90157482aba4095d20cae9045748123a4191d2088e903374839ba404dd20a6e902374831ba410dd2064e9072748093a4149d2044e9062748213a40c5d20e2e901174828ba4085d20) (by decide +kernel)
private theorem c6210 : Certified 6210 6255 := from_many 6210 (readRules 45 0x1fdd203ee905f74817ba41bdd209ee903e7483f3a4079d20bce902e748373a4139d207ae907d7480eba4175d205ae906d74826ba40b1d20d8e904c7481dba41edd2036e905b74815ba41add2096e903a7483d3a4069d20b4e902a748353a4129d2072e90797480cba4165d2052e906974824ba40a1d20) (by decide +kernel)
private theorem c6255 : Certified 6255 6300 := from_many 6255 (readRules 45 0x19dd608eeb0367583b3ac059d60aceb026758333ac119d606aeb0757580abac155d604aeb06575822bac0d1d60e8eb0147582a3ac091d60c8eb04475819bac1cdd6026eb05375811bac18dd6086eb032758393ac049d60a4eb022758313ac109d6062eb07175808bac145d6042eb06175820bac0fdd20) (by decide +kernel)
private theorem c6300 : Certified 6300 6345 := from_many 6300 (readRules 45 0x75d60baeb02d75836bac135d6078eb07c7580e3ac171d6058eb06c758263ac0edd60f6eb01b7582dbac0add60d6eb04b7581d3ac1e9d6034eb05a758153ac1a9d6094eb0397583cbac065d60b2eb02975834bac125d6070eb0787580c3ac161d6050eb068758243ac0ddd60eeeb0177582bbac09dd60) (by decide +kernel)
private theorem c6345 : Certified 6345 6390 := from_many 6345 (readRules 45 0x115da068ed0747680a3b4151da048ed064768223b40cdda0e6ed01376829bb408dda0c6ed043768193b41c9da024ed052768113b4189da084ed03176838bb4045da0a2ed02176830bb4105da07eeb07f7580fbac17dd605eeb06f75827bac0f9d60fceb01e7582f3ac0b9d60dceb04e7581ebac1f5d60) (by decide +kernel)
private theorem c6390 : Certified 6390 6435 := from_many 6390 (readRules 45 0x16dda056ed06b76825bb40e9da0f4ed01a7682d3b40a9da0d4ed04a7681cbb41e5da032ed05976814bb41a5da092ed0387683c3b4061da0b0ed028768343b4121da06eed0777680bbb415dda04eed06776823bb40d9da0eced0167682b3b4099da0cced0467681abb41d5da02aed05576812bb4195da0) (by decide +kernel)
private theorem c6435 : Certified 6435 6480 := from_many 6435 (readRules 45 0xdd9282ec942564a2232510d92822c944164a242a50dd5282ea942554a21aa504552882a943f7683fbb407dda0beed02f76837bb413dda07ced07e7680f3b4179da05ced06e768273b40f5da0faed01d7682ebb40b5da0daed04d7681e3b41f1da038ed05c768163b41b1da098ed03b7683dbb406dda0) (by decide +kernel)
private theorem c6480 : Certified 6480 6525 := from_many 6480 (readRules 45 0x15dd284ee946774a23ba50d9d28ece941674a2b3a5099d28cce944674a1aba51d5d282ae945574a12ba5195d288ae942474a323a5111d2866e947374a09ba514dd2846e946374a21ba50c9d28e4e941274a293a5089d28c4e944274a18ba51c5d2822e945174a10ba5185d2882e944865a2132d105968) (by decide +kernel)
private theorem c6525 : Certified 6525 6570 := from_many 6525 (readRules 45 0x13dd287ce947e74a0f3a5179d285ce946e74a273a50f5d28fae941d74a2eba50b5d28dae944d74a163a51b1d2898e943b74a3dba506dd28b6e942b74a35ba512dd2874e947a74a0d3a5169d2854e946a74a253a50e5d28f2e941974a2cba50a5d28d2e944974a143a51a1d2890e943774a3bba505dd28) (by decide +kernel)
private theorem c6570 : Certified 6570 6615 := from_many 6570 (readRules 45 0x159d684ceb46675a233ad0d5d68eaeb41575a2abad095d68caeb44575a1a3ad1d1d6828eb45475a123ad191d6888eb43375a39bad04dd68a6eb42375a31bad10dd6864eb47275a093ad149d6844eb46275a213ad0c5d68e2eb41175a28bad085d68c2eb44175a1fba51fdd283ee945f74a17ba51bdd28) (by decide +kernel)
private theorem c6615 : Certified 6615 6660 := from_many 6615 (readRules 45 0xf1d68f8eb41c75a2e3ad0b1d68d8eb44c75a1dbad1edd6836eb45b75a15bad1add6896eb43a75a3d3ad069d68b4eb42a75a353ad129d6872eb47975a0cbad165d6852eb46975a24bad0e1d68f0eb41875a2c3ad0a1d68d0eb44875a1bbad1ddd682eeb45775a13bad19dd688eeb43675a3b3ad059d68) (by decide +kernel)
private theorem c6660 : Certified 6660 6705 := from_many 6660 (readRules 45 0x91da8c8ed44476a19bb51cdda826ed45376a11bb518dda886ed43276a393b5049da8a4ed42276a313b5109da862ed47176a08bb5145da842ed46176a20bb50fdd68feeb41f75a2fbad0bdd68deeb44f75a1f3ad1f9d683ceb45e75a173ad1b9d689ceb43d75a3ebad075d68baeb42d75a36bad135d68) (by decide +kernel)
private theorem c6705 : Certified 6705 6750 := from_many 6705 (readRules 45 0x1e9da834ed45a76a153b51a9da894ed43976a3cbb5065da8b2ed42976a34bb5125da870ed47876a0c3b5161da850ed46876a243b50ddda8eeed41776a2bbb509dda8ceed44776a1b3b51d9da82ced45676a133b5199da88ced43576a3abb5055da8aaed42576a32bb5115da868ed47476a0a3b5151da8) (by decide +kernel)
private theorem c6750 : Certified 6750 6795 := from_many 6750 (readRules 45 0x18a128850943184a38c25046128a30942184a30c251061287eed47f76a0fbb517dda85eed46f76a27bb50f9da8fced41e76a2f3b50b9da8dced44e76a1ebb51f5da83aed45d76a16bb51b5da89aed43c76a3e3b5071da8b8ed42c76a363b5131da876ed47b76a0dbb516dda856ed46b76a25bb50e9da8) (by decide +kernel)
private theorem c6795 : Certified 6795 6840 := from_many 6795 (readRules 45 0x1e6128330945984a14c251a6128930942884a344251221286f0947784a0bc2515e1284f0946784a23c250da128ed0941684a2b42509a128cd0944684a1ac251d61282b0945584a12c251961288b0942484a32425112128670947384a09c2514e128470946384a21c250ca128e50941284a2942508a128) (by decide +kernel)
private theorem c6840 : Certified 6840 6885 := from_many 6840 (readRules 45 0x1c6168230b45185a10c2d186168830b43f84a3fc2507e128bf0942f84a37c2513e1287d0947e84a0f42517a1285d0946e84a274250f6128fb0941d84a2ec250b6128db0944d84a164251b2128990943b84a3dc2506e128b70942b84a35c2512e128750947a84a0d42516a128550946a84a254250e6128) (by decide +kernel)
private theorem c6885 : Certified 6885 6930 := from_many 6885 (readRules 45 0x1a2168910b43785a3bc2d05e168af0b42785a33c2d11e1686d0b47685a0b42d15a1684d0b46685a2342d0d6168eb0b41585a2ac2d096168cb0b44585a1a42d1d2168290b45485a1242d192168890b43385a39c2d04e168a70b42385a31c2d10e168650b47285a0942d14a168450b46285a2142d0c6168) (by decide +kernel)
private theorem c6930 : Certified 6930 6975 := from_many 6930 (readRules 45 0x7a168bd0b42e85a3742d13a1687b0b47d85a0ec2d1761685b0b46d85a26c2d0f2168f90b41c85a2e42d0b2168d90b44c85a1dc2d1ee168370b45b85a15c2d1ae168970b43a85a3d42d06a168b50b42a85a3542d12a168730b47985a0cc2d166168530b46985a24c2d0e2168f10b41885a2c42d0a2168) (by decide +kernel)
private theorem c6975 : Certified 6975 7020 := from_many 6975 (readRules 45 0x11a1a86b0d47586a0ac351561a84b0d46586a22c350d21a8e90d41486a2a4350921a8c90d44486a19c351ce1a8270d45386a11c3518e1a8870d43286a3943504a1a8a50d42286a3143510a1a8630d47186a08c351461a8430d46186a20c350fe168ff0b41f85a2fc2d0be168df0b44f85a1f42d1fa168) (by decide +kernel)
private theorem c7020 : Certified 7020 7065 := from_many 7020 (readRules 45 0x1721a8590d46c86a264350ee1a8f70d41b86a2dc350ae1a8d70d44b86a1d4351ea1a8350d45a86a154351aa1a8950d43986a3cc350661a8b30d42986a34c351261a8710d47886a0c4351621a8510d46886a244350de1a8ef0d41786a2bc3509e1a8cf0d44786a1b4351da1a82d0d45686a1343519a1a8) (by decide +kernel)
private theorem c7065 : Certified 7065 7110 := from_many 7065 (readRules 45 0xce1e8e70f41387a29c3d08e1e8c70f44387a1943d1ca1e8250f45287a1143d18a1e8850f43187a38c3d0461e8a30f42187a30c3d1061e87f0d47f86a0fc3517e1a85f0d46f86a27c350fa1a8fd0d41e86a2f4350ba1a8dd0d44e86a1ec351f61a83b0d45d86a16c351b61a89b0d43c86a3e4350721a8) (by decide +kernel)
private theorem c7110 : Certified 7110 7155 := from_many 7110 (readRules 45 0xaa1e8d50f44a87a1cc3d1e61e8330f45987a14c3d1a61e8930f43887a3c43d0621e8b10f42887a3443d1221e86f0f47787a0bc3d15e1e84f0f46787a23c3d0da1e8ed0f41687a2b43d09a1e8cd0f44687a1ac3d1d61e82b0f45587a12c3d1961e88b0f43487a3a43d0521e8a90f42487a3243d1121e8) (by decide +kernel)
private theorem c7155 : Certified 7155 7200 := from_many 7155 (readRules 45 0x1c00012800050000180002d000023f87a3fc3d07e1e8bf0f42f87a37c3d13e1e87d0f47e87a0f43d17a1e85d0f46e87a2743d0f61e8fb0f41d87a2ec3d0b61e8db0f44d87a1e43d1f21e8390f45c87a1643d1b21e8990f43b87a3dc3d06e1e8b70f42b87a35c3d12e1e8750f47a87a0d43d16a1e8) (by decide +kernel)
private theorem c7200 : Certified 7200 7245 := from_many 7200 (readRules 45 0x8cf0047f80147c009de0076f0035f8033fc0129e00a8f0065f80197c00c1e003ff001d3809ed80475c01fae00fd3006e9802f4c00da600dcf005e780273c00d9e0064f005e580272c00d960064b004e3801b1c00c8e006430039180108c00d06004830000d00000a0002c00006800054000480001d) (by decide +kernel)
private theorem c7245 : Certified 7245 7290 := from_many 7245 (readRules 45 0x8df0029380137c00f5e006df003b3801adc0114e008c7004738014bc009ce0047700003802d1c00a8e0047f00007802d3c00a9e00cf7004a38027bc0179e001cf0019f80287c017fe001ff001b78025bc0033e0098f000d780341c0135e00d0f004e78029fc0196e0074f0034f801e7c00d9e008af) (by decide +kernel)
private theorem c7290 : Certified 7290 7335 := from_many 7290 (readRules 45 0x1070060b80161c0122e001170061380165c0121e0010f0060f80163c0123e0011f0061780167c015de0025f005878009fc015ee002670058b800a1c01aae00aaf006af802afc0108e00b670004b800a9c010be00b7f00057800afc015fe0026f0058f800a3c00f4e006d7003af801abc0113e008bf) (by decide +kernel)
private theorem c7335 : Certified 7335 7380 := from_many 7335 (readRules 45 0x83f005af80023c0053e00857005bb80029c0056e00ae70012b802c1c004ee009f7005eb80075c0068e00a270060380081c006ee00d77004af80361c012fe0099f001838026fc0062e009ff005ef80077c0069e00a2f0060780083c006fe00d7f004b380363c0130e009a70018780271c0063e00907) (by decide +kernel)
private theorem c7380 : Certified 7380 7425 := from_many 7380 (readRules 45 0xd3f0062b80059c018ce001770024f8013dc0096e005070002b80051c000ce001570061f80339c0189e00cef0062f8005bc018de0017f002538013fc0097e0050f0002f80053c000de0015f0022b8010dc008be0043f0023380111c0026e001270023780113c0027e0012f006b3802a9c01ade00ab7) (by decide +kernel)
private theorem c7425 : Certified 7425 7470 := from_many 7425 (readRules 45 0x8ef0011380275c0176e001b700193801c1c0030e005a70038b801e1c00c3e006870033b80281c017ce001e7001ab80171c00fae007e70017b8016fc0111e00baf0006f800bbc00efe0048f00127801cbc0003e00c7f002af801cdc0004e00c87002b380295c0046e008f7001178030dc01a6e00c47) (by decide +kernel)
private theorem c7470 : Certified 7470 7515 := from_many 7470 (readRules 45 0x8d70028b80135c0153e00c9f0068f8024fc013be00bbf000df800cbc00e1e0018f002d7801c7c00f1e0066f003478019fc0141e00bef000f7800d7c00b9e007df003f7800bfc00b6e00887005d380035c005ce007770024380091c00e4e000170063b80155c00e7e0002f006478015bc014be0023f) (by decide +kernel)
private theorem c7515 : Certified 7515 7560 := from_many 7515 (readRules 45 0x3c7003238017dc00c5e005df001ef800e1c007ce0038f0025780109c0092e003cf001f7800e5c0043e002170053b80331c00e8e00697006978024dc013ce00bc7000e3800cdc0142e00bf7000fb800d9c012ae00197004bb80069c01a8e00997006a78026dc00f2e006c7003ab801a9c0112e008b7) (by decide +kernel)
private theorem c7560 : Certified 7560 7605 := from_many 7560 (readRules 45 0x7cf0037f80213c016de0009f0015780199c000fe0057f0021780203c00c9e007ff0031b8020dc016ae000870014b80185c000ee00577001eb80201c00bfe007f7002f380195c00c0e0063f002f780189c00bae003f7001cf80101c0075e000470001b80103c0076e0004f0001f80105c0077e0041f) (by decide +kernel)
private theorem c7605 : Certified 7605 7650 := from_many 7605 (readRules 45 0xb9700063800b5c0164e00cd70059b80337c00f8e006f70051b80291c0102e00827005338014dc0098e00a970064b802b3c001de00adf0007f8021bc0171e000bf001678021fc0173e000cf0016f802cbc0194e00b3f0065780345c0125e007bf003778028fc0149e0081f004178029bc00a7e004cf) (by decide +kernel)
private theorem c7650 : Certified 7650 7665 := from_many 7650 (readRules 15 0x349c0124e007b700373802a1c0199e00ac700073802b5c001ee00867005c38002dc0058e00877) (by decide +kernel)
private theorem j0_90 : Certified 0 90 := certified_append c0 c45
private theorem j90_180 : Certified 90 180 := certified_append c90 c135
private theorem j180_270 : Certified 180 270 := certified_append c180 c225
private theorem j270_360 : Certified 270 360 := certified_append c270 c315
private theorem j360_450 : Certified 360 450 := certified_append c360 c405
private theorem j450_540 : Certified 450 540 := certified_append c450 c495
private theorem j540_630 : Certified 540 630 := certified_append c540 c585
private theorem j630_720 : Certified 630 720 := certified_append c630 c675
private theorem j720_810 : Certified 720 810 := certified_append c720 c765
private theorem j810_900 : Certified 810 900 := certified_append c810 c855
private theorem j900_990 : Certified 900 990 := certified_append c900 c945
private theorem j990_1080 : Certified 990 1080 := certified_append c990 c1035
private theorem j1080_1170 : Certified 1080 1170 := certified_append c1080 c1125
private theorem j1170_1260 : Certified 1170 1260 := certified_append c1170 c1215
private theorem j1260_1350 : Certified 1260 1350 := certified_append c1260 c1305
private theorem j1350_1440 : Certified 1350 1440 := certified_append c1350 c1395
private theorem j1440_1530 : Certified 1440 1530 := certified_append c1440 c1485
private theorem j1530_1620 : Certified 1530 1620 := certified_append c1530 c1575
private theorem j1620_1710 : Certified 1620 1710 := certified_append c1620 c1665
private theorem j1710_1800 : Certified 1710 1800 := certified_append c1710 c1755
private theorem j1800_1890 : Certified 1800 1890 := certified_append c1800 c1845
private theorem j1890_1980 : Certified 1890 1980 := certified_append c1890 c1935
private theorem j1980_2070 : Certified 1980 2070 := certified_append c1980 c2025
private theorem j2070_2160 : Certified 2070 2160 := certified_append c2070 c2115
private theorem j2160_2250 : Certified 2160 2250 := certified_append c2160 c2205
private theorem j2250_2340 : Certified 2250 2340 := certified_append c2250 c2295
private theorem j2340_2430 : Certified 2340 2430 := certified_append c2340 c2385
private theorem j2430_2520 : Certified 2430 2520 := certified_append c2430 c2475
private theorem j2520_2610 : Certified 2520 2610 := certified_append c2520 c2565
private theorem j2610_2700 : Certified 2610 2700 := certified_append c2610 c2655
private theorem j2700_2790 : Certified 2700 2790 := certified_append c2700 c2745
private theorem j2790_2880 : Certified 2790 2880 := certified_append c2790 c2835
private theorem j2880_2970 : Certified 2880 2970 := certified_append c2880 c2925
private theorem j2970_3060 : Certified 2970 3060 := certified_append c2970 c3015
private theorem j3060_3150 : Certified 3060 3150 := certified_append c3060 c3105
private theorem j3150_3240 : Certified 3150 3240 := certified_append c3150 c3195
private theorem j3240_3330 : Certified 3240 3330 := certified_append c3240 c3285
private theorem j3330_3420 : Certified 3330 3420 := certified_append c3330 c3375
private theorem j3420_3510 : Certified 3420 3510 := certified_append c3420 c3465
private theorem j3510_3600 : Certified 3510 3600 := certified_append c3510 c3555
private theorem j3600_3690 : Certified 3600 3690 := certified_append c3600 c3645
private theorem j3690_3780 : Certified 3690 3780 := certified_append c3690 c3735
private theorem j3780_3870 : Certified 3780 3870 := certified_append c3780 c3825
private theorem j3870_3960 : Certified 3870 3960 := certified_append c3870 c3915
private theorem j3960_4050 : Certified 3960 4050 := certified_append c3960 c4005
private theorem j4050_4140 : Certified 4050 4140 := certified_append c4050 c4095
private theorem j4140_4230 : Certified 4140 4230 := certified_append c4140 c4185
private theorem j4230_4320 : Certified 4230 4320 := certified_append c4230 c4275
private theorem j4320_4410 : Certified 4320 4410 := certified_append c4320 c4365
private theorem j4410_4500 : Certified 4410 4500 := certified_append c4410 c4455
private theorem j4500_4590 : Certified 4500 4590 := certified_append c4500 c4545
private theorem j4590_4680 : Certified 4590 4680 := certified_append c4590 c4635
private theorem j4680_4770 : Certified 4680 4770 := certified_append c4680 c4725
private theorem j4770_4860 : Certified 4770 4860 := certified_append c4770 c4815
private theorem j4860_4950 : Certified 4860 4950 := certified_append c4860 c4905
private theorem j4950_5040 : Certified 4950 5040 := certified_append c4950 c4995
private theorem j5040_5130 : Certified 5040 5130 := certified_append c5040 c5085
private theorem j5130_5220 : Certified 5130 5220 := certified_append c5130 c5175
private theorem j5220_5310 : Certified 5220 5310 := certified_append c5220 c5265
private theorem j5310_5400 : Certified 5310 5400 := certified_append c5310 c5355
private theorem j5400_5490 : Certified 5400 5490 := certified_append c5400 c5445
private theorem j5490_5580 : Certified 5490 5580 := certified_append c5490 c5535
private theorem j5580_5670 : Certified 5580 5670 := certified_append c5580 c5625
private theorem j5670_5760 : Certified 5670 5760 := certified_append c5670 c5715
private theorem j5760_5850 : Certified 5760 5850 := certified_append c5760 c5805
private theorem j5850_5940 : Certified 5850 5940 := certified_append c5850 c5895
private theorem j5940_6030 : Certified 5940 6030 := certified_append c5940 c5985
private theorem j6030_6120 : Certified 6030 6120 := certified_append c6030 c6075
private theorem j6120_6210 : Certified 6120 6210 := certified_append c6120 c6165
private theorem j6210_6300 : Certified 6210 6300 := certified_append c6210 c6255
private theorem j6300_6390 : Certified 6300 6390 := certified_append c6300 c6345
private theorem j6390_6480 : Certified 6390 6480 := certified_append c6390 c6435
private theorem j6480_6570 : Certified 6480 6570 := certified_append c6480 c6525
private theorem j6570_6660 : Certified 6570 6660 := certified_append c6570 c6615
private theorem j6660_6750 : Certified 6660 6750 := certified_append c6660 c6705
private theorem j6750_6840 : Certified 6750 6840 := certified_append c6750 c6795
private theorem j6840_6930 : Certified 6840 6930 := certified_append c6840 c6885
private theorem j6930_7020 : Certified 6930 7020 := certified_append c6930 c6975
private theorem j7020_7110 : Certified 7020 7110 := certified_append c7020 c7065
private theorem j7110_7200 : Certified 7110 7200 := certified_append c7110 c7155
private theorem j7200_7290 : Certified 7200 7290 := certified_append c7200 c7245
private theorem j7290_7380 : Certified 7290 7380 := certified_append c7290 c7335
private theorem j7380_7470 : Certified 7380 7470 := certified_append c7380 c7425
private theorem j7470_7560 : Certified 7470 7560 := certified_append c7470 c7515
private theorem j7560_7650 : Certified 7560 7650 := certified_append c7560 c7605
private theorem j0_180 : Certified 0 180 := certified_append j0_90 j90_180
private theorem j180_360 : Certified 180 360 := certified_append j180_270 j270_360
private theorem j360_540 : Certified 360 540 := certified_append j360_450 j450_540
private theorem j540_720 : Certified 540 720 := certified_append j540_630 j630_720
private theorem j720_900 : Certified 720 900 := certified_append j720_810 j810_900
private theorem j900_1080 : Certified 900 1080 := certified_append j900_990 j990_1080
private theorem j1080_1260 : Certified 1080 1260 := certified_append j1080_1170 j1170_1260
private theorem j1260_1440 : Certified 1260 1440 := certified_append j1260_1350 j1350_1440
private theorem j1440_1620 : Certified 1440 1620 := certified_append j1440_1530 j1530_1620
private theorem j1620_1800 : Certified 1620 1800 := certified_append j1620_1710 j1710_1800
private theorem j1800_1980 : Certified 1800 1980 := certified_append j1800_1890 j1890_1980
private theorem j1980_2160 : Certified 1980 2160 := certified_append j1980_2070 j2070_2160
private theorem j2160_2340 : Certified 2160 2340 := certified_append j2160_2250 j2250_2340
private theorem j2340_2520 : Certified 2340 2520 := certified_append j2340_2430 j2430_2520
private theorem j2520_2700 : Certified 2520 2700 := certified_append j2520_2610 j2610_2700
private theorem j2700_2880 : Certified 2700 2880 := certified_append j2700_2790 j2790_2880
private theorem j2880_3060 : Certified 2880 3060 := certified_append j2880_2970 j2970_3060
private theorem j3060_3240 : Certified 3060 3240 := certified_append j3060_3150 j3150_3240
private theorem j3240_3420 : Certified 3240 3420 := certified_append j3240_3330 j3330_3420
private theorem j3420_3600 : Certified 3420 3600 := certified_append j3420_3510 j3510_3600
private theorem j3600_3780 : Certified 3600 3780 := certified_append j3600_3690 j3690_3780
private theorem j3780_3960 : Certified 3780 3960 := certified_append j3780_3870 j3870_3960
private theorem j3960_4140 : Certified 3960 4140 := certified_append j3960_4050 j4050_4140
private theorem j4140_4320 : Certified 4140 4320 := certified_append j4140_4230 j4230_4320
private theorem j4320_4500 : Certified 4320 4500 := certified_append j4320_4410 j4410_4500
private theorem j4500_4680 : Certified 4500 4680 := certified_append j4500_4590 j4590_4680
private theorem j4680_4860 : Certified 4680 4860 := certified_append j4680_4770 j4770_4860
private theorem j4860_5040 : Certified 4860 5040 := certified_append j4860_4950 j4950_5040
private theorem j5040_5220 : Certified 5040 5220 := certified_append j5040_5130 j5130_5220
private theorem j5220_5400 : Certified 5220 5400 := certified_append j5220_5310 j5310_5400
private theorem j5400_5580 : Certified 5400 5580 := certified_append j5400_5490 j5490_5580
private theorem j5580_5760 : Certified 5580 5760 := certified_append j5580_5670 j5670_5760
private theorem j5760_5940 : Certified 5760 5940 := certified_append j5760_5850 j5850_5940
private theorem j5940_6120 : Certified 5940 6120 := certified_append j5940_6030 j6030_6120
private theorem j6120_6300 : Certified 6120 6300 := certified_append j6120_6210 j6210_6300
private theorem j6300_6480 : Certified 6300 6480 := certified_append j6300_6390 j6390_6480
private theorem j6480_6660 : Certified 6480 6660 := certified_append j6480_6570 j6570_6660
private theorem j6660_6840 : Certified 6660 6840 := certified_append j6660_6750 j6750_6840
private theorem j6840_7020 : Certified 6840 7020 := certified_append j6840_6930 j6930_7020
private theorem j7020_7200 : Certified 7020 7200 := certified_append j7020_7110 j7110_7200
private theorem j7200_7380 : Certified 7200 7380 := certified_append j7200_7290 j7290_7380
private theorem j7380_7560 : Certified 7380 7560 := certified_append j7380_7470 j7470_7560
private theorem j7560_7665 : Certified 7560 7665 := certified_append j7560_7650 c7650
private theorem j0_360 : Certified 0 360 := certified_append j0_180 j180_360
private theorem j360_720 : Certified 360 720 := certified_append j360_540 j540_720
private theorem j720_1080 : Certified 720 1080 := certified_append j720_900 j900_1080
private theorem j1080_1440 : Certified 1080 1440 := certified_append j1080_1260 j1260_1440
private theorem j1440_1800 : Certified 1440 1800 := certified_append j1440_1620 j1620_1800
private theorem j1800_2160 : Certified 1800 2160 := certified_append j1800_1980 j1980_2160
private theorem j2160_2520 : Certified 2160 2520 := certified_append j2160_2340 j2340_2520
private theorem j2520_2880 : Certified 2520 2880 := certified_append j2520_2700 j2700_2880
private theorem j2880_3240 : Certified 2880 3240 := certified_append j2880_3060 j3060_3240
private theorem j3240_3600 : Certified 3240 3600 := certified_append j3240_3420 j3420_3600
private theorem j3600_3960 : Certified 3600 3960 := certified_append j3600_3780 j3780_3960
private theorem j3960_4320 : Certified 3960 4320 := certified_append j3960_4140 j4140_4320
private theorem j4320_4680 : Certified 4320 4680 := certified_append j4320_4500 j4500_4680
private theorem j4680_5040 : Certified 4680 5040 := certified_append j4680_4860 j4860_5040
private theorem j5040_5400 : Certified 5040 5400 := certified_append j5040_5220 j5220_5400
private theorem j5400_5760 : Certified 5400 5760 := certified_append j5400_5580 j5580_5760
private theorem j5760_6120 : Certified 5760 6120 := certified_append j5760_5940 j5940_6120
private theorem j6120_6480 : Certified 6120 6480 := certified_append j6120_6300 j6300_6480
private theorem j6480_6840 : Certified 6480 6840 := certified_append j6480_6660 j6660_6840
private theorem j6840_7200 : Certified 6840 7200 := certified_append j6840_7020 j7020_7200
private theorem j7200_7560 : Certified 7200 7560 := certified_append j7200_7380 j7380_7560
private theorem j0_720 : Certified 0 720 := certified_append j0_360 j360_720
private theorem j720_1440 : Certified 720 1440 := certified_append j720_1080 j1080_1440
private theorem j1440_2160 : Certified 1440 2160 := certified_append j1440_1800 j1800_2160
private theorem j2160_2880 : Certified 2160 2880 := certified_append j2160_2520 j2520_2880
private theorem j2880_3600 : Certified 2880 3600 := certified_append j2880_3240 j3240_3600
private theorem j3600_4320 : Certified 3600 4320 := certified_append j3600_3960 j3960_4320
private theorem j4320_5040 : Certified 4320 5040 := certified_append j4320_4680 j4680_5040
private theorem j5040_5760 : Certified 5040 5760 := certified_append j5040_5400 j5400_5760
private theorem j5760_6480 : Certified 5760 6480 := certified_append j5760_6120 j6120_6480
private theorem j6480_7200 : Certified 6480 7200 := certified_append j6480_6840 j6840_7200
private theorem j7200_7665 : Certified 7200 7665 := certified_append j7200_7560 j7560_7665
private theorem j0_1440 : Certified 0 1440 := certified_append j0_720 j720_1440
private theorem j1440_2880 : Certified 1440 2880 := certified_append j1440_2160 j2160_2880
private theorem j2880_4320 : Certified 2880 4320 := certified_append j2880_3600 j3600_4320
private theorem j4320_5760 : Certified 4320 5760 := certified_append j4320_5040 j5040_5760
private theorem j5760_7200 : Certified 5760 7200 := certified_append j5760_6480 j6480_7200
private theorem j0_2880 : Certified 0 2880 := certified_append j0_1440 j1440_2880
private theorem j2880_5760 : Certified 2880 5760 := certified_append j2880_4320 j4320_5760
private theorem j5760_7665 : Certified 5760 7665 := certified_append j5760_7200 j7200_7665
private theorem j0_5760 : Certified 0 5760 := certified_append j0_2880 j2880_5760
private theorem j0_7665 : Certified 0 7665 := certified_append j0_5760 j5760_7665
theorem result : BasisPart 0 7665 := fromCert j0_7665
end FourModuloCompactBasis

theorem Mod3.four_m_basis1_0 : Mod3.four_m_basis1_0.Statement := FourModuloCompactBasis.result
