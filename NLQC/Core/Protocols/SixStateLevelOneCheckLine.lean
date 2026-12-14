module

public import NLQC.Core.Protocols.SixStateLevelOneData

@[expose] public section

/-!
# Kernel check of the line certificate

`lineCert_check` (the class sums, `Cert.Check`) and `lineCert_psd` (`Z ≥ 0` from the exact
`LDLᵀ` certificate of its real block form), both by `decide +kernel`.
-/

namespace NLQC.Core.SixStateLevelOne

open NLQC.Math
open scoped ComplexOrder

set_option maxRecDepth 100000

theorem lineCert_check : lineCert.Check := by decide +kernel

theorem linePsd_check : linePsd.check (2 * 26) (realBlockN 26 lineCert.zr lineCert.zi) = true := by
  decide +kernel

theorem lineCert_psd : lineCert.Z.PosSemidef :=
  lineCert.posSemidef_Z (PsdCert.Data.posSemidef_of_check linePsd_check)

end NLQC.Core.SixStateLevelOne
