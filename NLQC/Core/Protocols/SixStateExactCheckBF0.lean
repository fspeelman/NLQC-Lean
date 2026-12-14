module

public import NLQC.Core.Protocols.SixStateExactDataB1

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: fiber identities (1/2)

The normal forms of the row-pair chunks of the parts `c00`, `c10` of
`exactB` are the stored lists, and the normal forms of their concatenations are those of the
targets (`decide +kernel`).
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_c00_chunk0 :
    nf (exactB.c00.ents 0 10) = gXB00_0.map entOf := by
  decide +kernel

theorem exactB_c00_chunk1 :
    nf (exactB.c00.ents 10 20) = gXB00_1.map entOf := by
  decide +kernel

theorem exactB_c00_chunk2 :
    nf (exactB.c00.ents 20 30) = gXB00_2.map entOf := by
  decide +kernel

theorem exactB_c00_chunk3 :
    nf (exactB.c00.ents 30 40) = gXB00_3.map entOf := by
  decide +kernel

theorem exactB_c00_chunk4 :
    nf (exactB.c00.ents 40 50) = gXB00_4.map entOf := by
  decide +kernel

theorem exactB_c00_chunk5 :
    nf (exactB.c00.ents 50 61) = gXB00_5.map entOf := by
  decide +kernel

theorem exactB_c00_merge :
    nf (gXB00_0.map entOf ++ gXB00_1.map entOf ++ gXB00_2.map entOf ++ gXB00_3.map entOf ++
      gXB00_4.map entOf ++ gXB00_5.map entOf) =
      nf (tgtEnts exactB.c00.kap exactB.c00.lam exactB.c00.half) := by
  decide +kernel

theorem exactB_c10_chunk0 :
    nf (exactB.c10.ents 0 10) = gXB10_0.map entOf := by
  decide +kernel

theorem exactB_c10_chunk1 :
    nf (exactB.c10.ents 10 20) = gXB10_1.map entOf := by
  decide +kernel

theorem exactB_c10_chunk2 :
    nf (exactB.c10.ents 20 30) = gXB10_2.map entOf := by
  decide +kernel

theorem exactB_c10_chunk3 :
    nf (exactB.c10.ents 30 40) = gXB10_3.map entOf := by
  decide +kernel

theorem exactB_c10_chunk4 :
    nf (exactB.c10.ents 40 50) = gXB10_4.map entOf := by
  decide +kernel

theorem exactB_c10_chunk5 :
    nf (exactB.c10.ents 50 61) = gXB10_5.map entOf := by
  decide +kernel

theorem exactB_c10_merge :
    nf (gXB10_0.map entOf ++ gXB10_1.map entOf ++ gXB10_2.map entOf ++ gXB10_3.map entOf ++
      gXB10_4.map entOf ++ gXB10_5.map entOf) =
      nf (tgtEnts exactB.c10.kap exactB.c10.lam exactB.c10.half) := by
  decide +kernel

theorem exactB_words : exactB.c00.WordsOk := by decide +kernel

end NLQC.Core.SixStateLevelTwo
