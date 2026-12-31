module

public import Mathlib.Data.Fin.Basic

public section

namespace K3HermanRings

/- Named witnesses for the numerals shared by the standalone statements
and the proof files. This keeps the names independent of the order in
which Lean extracts auxiliary proofs in a module. -/
namespace Numerals

theorem two_ne : NeZero (2 : ℕ) := inferInstance
theorem two : Nat.AtLeastTwo 2 := inferInstance
theorem three : Nat.AtLeastTwo 3 := inferInstance
theorem four : Nat.AtLeastTwo 4 := inferInstance
theorem seven : Nat.AtLeastTwo 7 := inferInstance
theorem eight : Nat.AtLeastTwo 8 := inferInstance

attribute [scoped instance 2000] two_ne two three four seven eight

end Numerals

end K3HermanRings
end
