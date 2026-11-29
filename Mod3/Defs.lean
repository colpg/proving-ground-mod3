/-!
# Circuits over all two-input gates

A circuit is a list of gates. The wires are numbered: first the `n` inputs, then one wire for each
gate, in order. A gate reads two wires and applies one of the sixteen functions of two bits.

The conventions, because they are what a prover asks first:

* **A wire that does not exist reads `false`**, inside a gate and at the output alike. A gate that
  names its own wire, or a later one, therefore reads `false` there.
* A gate's function is its truth table, a number from 0 to 15: on input values `a` and `b` the gate
  gives bit `2 * a + b` of that number. So 8 is "and", 14 is "or", 6 is "exclusive or", 1 is "nor",
  9 is "equal". Only the four low bits of the number are ever read.
* **Every gate counts**, whatever its function. Negation is not free. Inside a circuit it needs no
  gate of its own: with all sixteen functions it can be folded into each gate that reads the wire,
  or into the gate that makes it. The one exception is an input negated at the output itself,
  which takes one gate: table 3 negates a gate's first wire, and table 5 its second.
* Input number `k` of length `n` is `bits n k`: wire `i` carries bit `i` of `k`.
* The circuit's value is read at one wire, `out`, which may be any wire.
-/

namespace Mod3

/-- A gate: a truth table from 0 to 15, and the two wires it reads. -/
structure Gate where
  op : Nat
  a : Nat
  b : Nat

/-- The value of a gate, given the values of the wires before it. -/
def Gate.eval (g : Gate) (w : List Bool) : Bool :=
  g.op.testBit (2 * (w.getD g.a false).toNat + (w.getD g.b false).toNat)

/-- All wire values of a circuit on an input: the input bits, then one value for each gate. -/
def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.eval w]) x

/-- The `n` low bits of `k`, lowest first: input number `k` of length `n`. -/
def bits (n k : Nat) : List Bool :=
  (List.range n).map fun i => k.testBit i

/-- The circuit `gs`, read at wire `out`, agrees with `f` on every input of length `n`. -/
def Computes (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) : Prop :=
  ∀ k, k < 2 ^ n → (run gs (bits n k)).getD out false = f (bits n k)

instance (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) : Decidable (Computes n gs out f) := by
  unfold Computes; infer_instance

/-- Some circuit with at most `s` gates computes `f` on inputs of length `n`. -/
def HasSize (n : Nat) (f : List Bool → Bool) (s : Nat) : Prop :=
  ∃ (gs : List Gate) (out : Nat), gs.length ≤ s ∧ Computes n gs out f

/-- How many of the bits are true. -/
def ones (x : List Bool) : Nat := x.count true

/-- The number of true inputs leaves remainder `r` on division by 3. -/
def mod3 (r : Nat) (x : List Bool) : Bool := ones x % 3 == r

-- The conventions above, each checked.
example : (Gate.mk 8 0 1).eval [true, true] = true := by decide
example : (Gate.mk 6 0 1).eval [true, true] = false := by decide
example : (Gate.mk 1 0 1).eval [false, false] = true := by decide
example : (Gate.mk 8 0 7).eval [true, true] = false := by decide
example : (Gate.mk 24 0 1).eval [true, true] = true := by decide
example : bits 3 6 = [false, true, true] := by decide
example : run [⟨6, 0, 1⟩, ⟨8, 2, 3⟩] [true, false] = [true, false, true, false] := by decide
example : mod3 0 [true, true, true] = true := by decide
example : HasSize 2 (mod3 1) 1 := ⟨[⟨6, 0, 1⟩], 2, by decide, by decide⟩

end Mod3
