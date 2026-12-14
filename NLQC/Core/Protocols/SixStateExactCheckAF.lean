module

public import NLQC.Core.Protocols.SixStateExactDataA1

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactA`: the fiber identities

The normal forms of the six row-pair chunks of the rational part `exactA.c0` and of the `√2`
part `exactA.c1` are the stored lists, and the normal forms of their concatenations are those of
the targets (`decide +kernel`).
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactA_c0_chunk0 :
    nf (exactA.c0.ents 0 10) = gXA0_0.map entOf := by
  decide +kernel

theorem exactA_c0_chunk1 :
    nf (exactA.c0.ents 10 20) = gXA0_1.map entOf := by
  decide +kernel

theorem exactA_c0_chunk2 :
    nf (exactA.c0.ents 20 30) = gXA0_2.map entOf := by
  decide +kernel

theorem exactA_c0_chunk3 :
    nf (exactA.c0.ents 30 40) = gXA0_3.map entOf := by
  decide +kernel

theorem exactA_c0_chunk4 :
    nf (exactA.c0.ents 40 50) = gXA0_4.map entOf := by
  decide +kernel

theorem exactA_c0_chunk5 :
    nf (exactA.c0.ents 50 61) = gXA0_5.map entOf := by
  decide +kernel

theorem exactA_c0_merge :
    nf (gXA0_0.map entOf ++ gXA0_1.map entOf ++ gXA0_2.map entOf ++ gXA0_3.map entOf ++ gXA0_4.map
      entOf ++ gXA0_5.map entOf) =
      nf (tgtEnts exactA.c0.kap exactA.c0.lam exactA.c0.half) := by
  decide +kernel

theorem exactA_c1_chunk0 :
    nf (exactA.c1.ents 0 10) = gXA1_0.map entOf := by
  decide +kernel

theorem exactA_c1_chunk1 :
    nf (exactA.c1.ents 10 20) = gXA1_1.map entOf := by
  decide +kernel

theorem exactA_c1_chunk2 :
    nf (exactA.c1.ents 20 30) = gXA1_2.map entOf := by
  decide +kernel

theorem exactA_c1_chunk3 :
    nf (exactA.c1.ents 30 40) = gXA1_3.map entOf := by
  decide +kernel

theorem exactA_c1_chunk4 :
    nf (exactA.c1.ents 40 50) = gXA1_4.map entOf := by
  decide +kernel

theorem exactA_c1_chunk5 :
    nf (exactA.c1.ents 50 61) = gXA1_5.map entOf := by
  decide +kernel

theorem exactA_c1_merge :
    nf (gXA1_0.map entOf ++ gXA1_1.map entOf ++ gXA1_2.map entOf ++ gXA1_3.map entOf ++ gXA1_4.map
      entOf ++ gXA1_5.map entOf) =
      nf (tgtEnts exactA.c1.kap exactA.c1.lam exactA.c1.half) := by
  decide +kernel

theorem exactA_words : exactA.c0.WordsOk := by decide +kernel

end NLQC.Core.SixStateLevelTwo
