import Erdos917.RateCriterion

/-! Slopes and triangle weight for the checked integer certificates. -/

namespace Erdos917.Slots.Certificate778

noncomputable def systemRows :=
  Selected.centerSystem 778 [1,2,3,4,6,10,18]
    [(1,2),(1,6),(2,2),(2,6),(3,2),(3,6),(4,2),(4,6),(6,2),(6,6),(10,2),(10,6),(16,2),(16,6)]
    [(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,2,2)]

end Erdos917.Slots.Certificate778
