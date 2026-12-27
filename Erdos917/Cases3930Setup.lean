import Erdos917.ChainTransfer

/-! Price parameters for the checked integer certificates. -/

namespace Erdos917.Slots.Certificate3930

noncomputable def parameters : Expanded.Prices where
  degree := [1,2,3,4,6,9,14,24,42]
  rectangle := [(1,1,1),(1,1,2),(1,1,3),(1,1,6),(1,1,12),(2,1,1),(2,1,2),(2,1,3),(2,1,4),(2,1,6),(2,1,10),(2,1,20),(3,1,1),(3,1,2),(3,1,3),(3,1,6),(3,1,10),(4,1,1),(4,1,2),(4,1,4),(4,1,8),(5,1,4),(6,1,1),(6,1,2),(6,1,3),(6,1,6),(8,1,3),(10,1,2),(10,1,4),(10,1,8),(12,1,1),(12,1,14),(16,1,5),(24,1,2),(24,1,8)]

noncomputable def systemRows :=
  Expanded.chains parameters [1,2,3,4,6,9,14] [4,8,12,18,28,48]

end Erdos917.Slots.Certificate3930
