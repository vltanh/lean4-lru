module

public import Lru.Window

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

theorem range1 : Window (50/100) (61/100) (34/100) (420/100) (1030/100) (1600/100) := by
  constructor
  · norm_num
  · norm_num
  · apply space_cert (190/100) <;> norm_num [upperExp]
  · apply space_cert (261/100) <;> norm_num [upperExp]
  · apply space_cert (299/100) <;> norm_num [upperExp]
  · norm_num [upperExp]
  · norm_num [poly,min_def]
  · norm_num [poly,min_def]

theorem range2 : Window (61/100) (81/100) (45/100) (260/100) (780/100) (1350/100) := by
  constructor
  · norm_num
  · norm_num
  · apply space_cert (156/100) <;> norm_num [upperExp]
  · apply space_cert (238/100) <;> norm_num [upperExp]
  · apply space_cert (284/100) <;> norm_num [upperExp]
  · norm_num [upperExp]
  · norm_num [poly,min_def]
  · norm_num [poly,min_def]

theorem range3 : Window (81/100) (96/100) (63/100) (140/100) (620/100) (1100/100) := by
  constructor
  · norm_num
  · norm_num
  · apply space_cert (118/100) <;> norm_num [upperExp]
  · apply space_cert (220/100) <;> norm_num [upperExp]
  · apply space_cert (267/100) <;> norm_num [upperExp]
  · norm_num [upperExp]
  · norm_num [poly,min_def]
  · norm_num [poly,min_def]

theorem range4 : Window (96/100) (118/100) (75/100) 1 (420/100) (820/100) := by
  constructor
  · norm_num
  · norm_num
  · exact Or.inl rfl
  · apply space_cert (190/100) <;> norm_num [upperExp]
  · apply space_cert (242/100) <;> norm_num [upperExp]
  · norm_num [upperExp]
  · norm_num [poly,min_def]
  · norm_num [poly,min_def]

theorem range5 : Window (118/100) (145/100) (91/100) 1 (210/100) (540/100) := by
  constructor
  · norm_num
  · norm_num
  · exact Or.inl rfl
  · apply space_cert (143/100) <;> norm_num [upperExp]
  · apply space_cert (209/100) <;> norm_num [upperExp]
  · norm_num [upperExp]
  · norm_num [poly,min_def]
  · norm_num [poly,min_def]

theorem range6 : Window (145/100) (177/100) (127/100) 1 1 (280/100) := by
  constructor
  · norm_num
  · norm_num
  · exact Or.inl rfl
  · exact Or.inl rfl
  · apply space_cert (161/100) <;> norm_num [upperExp]
  · norm_num [upperExp]
  · norm_num [poly,min_def]
  · norm_num [poly,min_def]

theorem range7 : Window (177/100) (190/100) (183/100) 1 1 (180/100) := by
  constructor
  · norm_num
  · norm_num
  · exact Or.inl rfl
  · exact Or.inl rfl
  · apply space_cert (133/100) <;> norm_num [upperExp]
  · norm_num [upperExp]
  · norm_num [poly,min_def]
  · norm_num [poly,min_def]

end
end Lru.Price
