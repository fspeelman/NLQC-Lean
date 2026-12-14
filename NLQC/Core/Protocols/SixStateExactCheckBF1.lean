module

public import NLQC.Core.Protocols.SixStateExactDataB1

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: fiber identities (2/2)

The normal forms of the row-pair chunks of the parts `c01`, `c11` of
`exactB` are the stored lists, and the normal forms of their concatenations are those of the
targets (`decide +kernel`).
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_c01_chunk0 :
    nf (exactB.c01.ents 0 10) = gXB01_0.map entOf := by
  decide +kernel

theorem exactB_c01_chunk1 :
    nf (exactB.c01.ents 10 20) = gXB01_1.map entOf := by
  decide +kernel

theorem exactB_c01_chunk2 :
    nf (exactB.c01.ents 20 30) = gXB01_2.map entOf := by
  decide +kernel

theorem exactB_c01_chunk3 :
    nf (exactB.c01.ents 30 40) = gXB01_3.map entOf := by
  decide +kernel

theorem exactB_c01_chunk4 :
    nf (exactB.c01.ents 40 50) = gXB01_4.map entOf := by
  decide +kernel

theorem exactB_c01_chunk5 :
    nf (exactB.c01.ents 50 61) = gXB01_5.map entOf := by
  decide +kernel

theorem exactB_c01_merge :
    nf (gXB01_0.map entOf ++ gXB01_1.map entOf ++ gXB01_2.map entOf ++ gXB01_3.map entOf ++
      gXB01_4.map entOf ++ gXB01_5.map entOf) =
      nf (tgtEnts exactB.c01.kap exactB.c01.lam exactB.c01.half) := by
  decide +kernel

theorem exactB_c11_chunk0 :
    nf (exactB.c11.ents 0 10) = gXB11_0.map entOf := by
  decide +kernel

theorem exactB_c11_chunk1 :
    nf (exactB.c11.ents 10 20) = gXB11_1.map entOf := by
  decide +kernel

theorem exactB_c11_chunk2 :
    nf (exactB.c11.ents 20 30) = gXB11_2.map entOf := by
  decide +kernel

theorem exactB_c11_chunk3 :
    nf (exactB.c11.ents 30 40) = gXB11_3.map entOf := by
  decide +kernel

theorem exactB_c11_chunk4 :
    nf (exactB.c11.ents 40 50) = gXB11_4.map entOf := by
  decide +kernel

theorem exactB_c11_chunk5 :
    nf (exactB.c11.ents 50 61) = gXB11_5.map entOf := by
  decide +kernel

theorem exactB_c11_merge :
    nf (gXB11_0.map entOf ++ gXB11_1.map entOf ++ gXB11_2.map entOf ++ gXB11_3.map entOf ++
      gXB11_4.map entOf ++ gXB11_5.map entOf) =
      nf (tgtEnts exactB.c11.kap exactB.c11.lam exactB.c11.half) := by
  decide +kernel

end NLQC.Core.SixStateLevelTwo
