module

public import NLQC.Core.Protocols.SixStateExactCheckBP12a
public import NLQC.Core.Protocols.SixStateExactCheckBP12b

@[expose] public section

namespace NLQC.Core.SixStateLevelTwo

theorem exactB_face12 : exactBFaceChunk 12 = true :=
  exactBFaceChunk_of_halves 12 exactB_face12a exactB_face12b

end NLQC.Core.SixStateLevelTwo
