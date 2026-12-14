module

public import NLQC.Core.Protocols.SixStateExactCheckBP14a
public import NLQC.Core.Protocols.SixStateExactCheckBP14b

@[expose] public section

namespace NLQC.Core.SixStateLevelTwo

theorem exactB_face14 : exactBFaceChunk 14 = true :=
  exactBFaceChunk_of_halves 14 exactB_face14a exactB_face14b

end NLQC.Core.SixStateLevelTwo
