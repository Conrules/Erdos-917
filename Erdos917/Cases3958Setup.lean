import Erdos917.WitnessTransfer

/-! Price parameters for the checked integer certificates. -/

namespace Erdos917.Slots.Certificate3958

noncomputable def parameters : Expanded.Prices where
  degree := [1,2,3,4,6,9,14,24,42]
  rectangle := [(1,1,1),(1,1,2),(1,1,3),(1,1,6),(1,1,12),(2,1,1),(2,1,2),(2,1,3),(2,1,4),(2,1,6),(2,1,10),(2,1,20),(3,1,1),(3,1,2),(3,1,3),(3,1,6),(3,1,10),(4,1,1),(4,1,2),(4,1,4),(4,1,8),(5,1,4),(6,1,1),(6,1,2),(6,1,3),(6,1,6),(8,1,3),(10,1,2),(10,1,4),(10,1,8),(12,1,1),(12,1,14),(16,1,5),(24,1,2),(24,1,8)]

noncomputable def settings : Expanded.RefinedPrices where
  old := parameters
  shared := [1,2,3,4,6,9,14]
  pairs := [(6,2),(6,6),(10,2),(10,6),(16,2),(16,6),(24,2),(24,6)]
  incidences := [(1,1,5),(2,1,5),(2,2,5),(3,1,5),(3,2,5),(3,4,5),(4,2,5),(4,4,5),
    (5,2,5),(5,4,5),(6,2,5),(6,4,5),(8,2,5),(9,5,5),(12,6,5)]
  exterior := [(2,4),(2,10),(3,5),(3,12),(4,6),(4,10),(4,18),(5,8),(5,14),(6,10),
    (6,16),(8,16),(10,16),(12,24),(16,24),(20,40),(22,26),(24,60),(32,100)]

noncomputable def linkedSettings : Expanded.LinkedPrices where
  old := settings
  links := [1,2,3,4,6,10]
  places := [(4,2),(4,24),(6,2),(6,24),(8,2),(8,24),(10,2),(10,24),(11,2),(11,24),(12,2),(12,24),(14,2),(14,24),(16,2),(16,24),(18,2),(18,24),(20,2),(20,24),(24,2),(24,24)]

noncomputable def configuration : Expanded.WitnessPrices where
  old := linkedSettings
  caps := [(3,4),(5,5),(6,15),(7,8),(8,20),(9,4),(10,8),(12,6),(14,7),(16,6),(18,6),(20,6),(24,4),(28,4),(33,4),(40,4),(48,4),(60,3),(84,3)]
  representatives := [(2,1),(2,4),(4,1),(4,4),(6,1),(6,4),(8,1),(8,4),(10,1),(10,4),(12,1),(12,4),(14,1),(14,4),(16,1),(16,4)]
  pairs := [(0,40),(0,80),(0,140),(0,200),(0,300),(0,440),(30,40),(30,80),(30,140),(30,200),(30,300),(30,440),(80,40),(80,80),(80,140),(80,200),(80,300),(80,440)]
  demand := [(0,50),(0,100),(0,150),(0,220),(0,300),(0,420),(35,50),(35,100),(35,150),(35,220),(35,300),(35,420),(85,50),(85,100),(85,150),(85,220),(85,300),(85,420)]

noncomputable def systemRows := Expanded.witnessSystem 776 configuration

theorem small : ∀ k ∈ linkedSettings.links, k ≤ 64 := by
  simp only [linkedSettings,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide

end Erdos917.Slots.Certificate3958
