module

public import NLQC.Core.Protocols.SixStateExactCheckBP13a
public import NLQC.Core.Protocols.SixStateExactCheckBP13b

@[expose] public section

namespace NLQC.Core.SixStateLevelTwo

theorem exactB_face13 : exactBFaceChunk 13 = true :=
  exactBFaceChunk_of_halves 13 exactB_face13a exactB_face13b

end NLQC.Core.SixStateLevelTwo
