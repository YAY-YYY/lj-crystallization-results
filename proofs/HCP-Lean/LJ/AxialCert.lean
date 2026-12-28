import LJ.AxialNumbers
import LJ.Panels

/-! Exact comparisons and coverage for the axial proof. -/
namespace LJ.AxialCert
open Exact

set_option maxHeartbeats 1500000

theorem outer80 : On (fun x => -(171/20) < axial x) (80/1000) (89/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num80_30).2
    (box (by decide) (by decide) num89_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer89 : On (fun x => -(171/20) < axial x) (89/1000) (102/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num89_30).2
    (box (by decide) (by decide) num102_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer102 : On (fun x => -(171/20) < axial x) (102/1000) (116/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num102_30).2
    (box (by decide) (by decide) num116_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer116 : On (fun x => -(171/20) < axial x) (116/1000) (134/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num116_30).2
    (box (by decide) (by decide) num134_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer134 : On (fun x => -(171/20) < axial x) (134/1000) (156/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num134_30).2
    (box (by decide) (by decide) num156_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer156 : On (fun x => -(171/20) < axial x) (156/1000) (184/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num156_30).2
    (box (by decide) (by decide) num184_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer184 : On (fun x => -(171/20) < axial x) (184/1000) (216/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num184_30).2
    (box (by decide) (by decide) num216_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer216 : On (fun x => -(171/20) < axial x) (216/1000) (250/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num216_30).2
    (box (by decide) (by decide) num250_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer250 : On (fun x => -(171/20) < axial x) (250/1000) (284/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num250_30).2
    (box (by decide) (by decide) num284_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer284 : On (fun x => -(171/20) < axial x) (284/1000) (317/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num284_30).2
    (box (by decide) (by decide) num317_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer317 : On (fun x => -(171/20) < axial x) (317/1000) (348/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num317_30).2
    (box (by decide) (by decide) num348_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer348 : On (fun x => -(171/20) < axial x) (348/1000) (376/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num348_30).2
    (box (by decide) (by decide) num376_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer376 : On (fun x => -(171/20) < axial x) (376/1000) (401/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num376_30).2
    (box (by decide) (by decide) num401_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer401 : On (fun x => -(171/20) < axial x) (401/1000) (423/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num401_30).2
    (box (by decide) (by decide) num423_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer423 : On (fun x => -(171/20) < axial x) (423/1000) (442/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num423_30).2
    (box (by decide) (by decide) num442_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer442 : On (fun x => -(171/20) < axial x) (442/1000) (458/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num442_30).2
    (box (by decide) (by decide) num458_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer458 : On (fun x => -(171/20) < axial x) (458/1000) (472/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num458_30).2
    (box (by decide) (by decide) num472_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer472 : On (fun x => -(171/20) < axial x) (472/1000) (484/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num472_30).2
    (box (by decide) (by decide) num484_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer484 : On (fun x => -(171/20) < axial x) (484/1000) (494/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num484_30).2
    (box (by decide) (by decide) num494_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer494 : On (fun x => -(171/20) < axial x) (494/1000) (502/1000) := by
  apply energy_panel (by norm_num) (box (by decide) (by decide) num494_30).2
    (box (by decide) (by decide) num502_60).1
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem outer : On (fun x => -(171/20) < axial x) (80/1000) (502/1000) := by
  exact (On.join (On.join (On.join (On.join outer80 outer89) (On.join outer102 (On.join outer116 outer134))) (On.join (On.join outer156 outer184) (On.join outer216 (On.join outer250 outer284)))) (On.join (On.join (On.join outer317 outer348) (On.join outer376 (On.join outer401 outer423))) (On.join (On.join outer442 outer458) (On.join outer472 (On.join outer484 outer494)))))

theorem slope502 : On (fun x => statD x < 0) (502/1000) (522/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num522_30).1
    (box (by decide) (by decide) num502_60).2
    (box (by decide) (by decide) num502_31).2
    (box (by decide) (by decide) num502_61).2
    (box (by decide) (by decide) num502_32).2
    (box (by decide) (by decide) num522_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope522 : On (fun x => statD x < 0) (522/1000) (543/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num543_30).1
    (box (by decide) (by decide) num522_60).2
    (box (by decide) (by decide) num522_31).2
    (box (by decide) (by decide) num522_61).2
    (box (by decide) (by decide) num522_32).2
    (box (by decide) (by decide) num543_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope543 : On (fun x => statD x < 0) (543/1000) (565/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num565_30).1
    (box (by decide) (by decide) num543_60).2
    (box (by decide) (by decide) num543_31).2
    (box (by decide) (by decide) num543_61).2
    (box (by decide) (by decide) num543_32).2
    (box (by decide) (by decide) num565_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope565 : On (fun x => statD x < 0) (565/1000) (587/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num587_30).1
    (box (by decide) (by decide) num565_60).2
    (box (by decide) (by decide) num565_31).2
    (box (by decide) (by decide) num565_61).2
    (box (by decide) (by decide) num565_32).2
    (box (by decide) (by decide) num587_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope587 : On (fun x => statD x < 0) (587/1000) (610/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num610_30).1
    (box (by decide) (by decide) num587_60).2
    (box (by decide) (by decide) num587_31).2
    (box (by decide) (by decide) num587_61).2
    (box (by decide) (by decide) num587_32).2
    (box (by decide) (by decide) num610_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope610 : On (fun x => statD x < 0) (610/1000) (632/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num632_30).1
    (box (by decide) (by decide) num610_60).2
    (box (by decide) (by decide) num610_31).2
    (box (by decide) (by decide) num610_61).2
    (box (by decide) (by decide) num610_32).2
    (box (by decide) (by decide) num632_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope632 : On (fun x => statD x < 0) (632/1000) (654/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num654_30).1
    (box (by decide) (by decide) num632_60).2
    (box (by decide) (by decide) num632_31).2
    (box (by decide) (by decide) num632_61).2
    (box (by decide) (by decide) num632_32).2
    (box (by decide) (by decide) num654_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope654 : On (fun x => statD x < 0) (654/1000) (675/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num675_30).1
    (box (by decide) (by decide) num654_60).2
    (box (by decide) (by decide) num654_31).2
    (box (by decide) (by decide) num654_61).2
    (box (by decide) (by decide) num654_32).2
    (box (by decide) (by decide) num675_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope675 : On (fun x => statD x < 0) (675/1000) (694/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num694_30).1
    (box (by decide) (by decide) num675_60).2
    (box (by decide) (by decide) num675_31).2
    (box (by decide) (by decide) num675_61).2
    (box (by decide) (by decide) num675_32).2
    (box (by decide) (by decide) num694_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope694 : On (fun x => statD x < 0) (694/1000) (712/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num712_30).1
    (box (by decide) (by decide) num694_60).2
    (box (by decide) (by decide) num694_31).2
    (box (by decide) (by decide) num694_61).2
    (box (by decide) (by decide) num694_32).2
    (box (by decide) (by decide) num712_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope712 : On (fun x => statD x < 0) (712/1000) (728/1000) := by
  apply slope_panel (by norm_num) (box (by decide) (by decide) num728_30).1
    (box (by decide) (by decide) num712_60).2
    (box (by decide) (by decide) num712_31).2
    (box (by decide) (by decide) num712_61).2
    (box (by decide) (by decide) num712_32).2
    (box (by decide) (by decide) num728_62).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem slope : On (fun x => statD x < 0) (502/1000) (728/1000) := by
  exact (On.join (On.join (On.join slope502 slope522) (On.join slope543 (On.join slope565 slope587))) (On.join (On.join slope610 (On.join slope632 slope654)) (On.join slope675 (On.join slope694 slope712))))

theorem right728 : On (fun x => stat x < 0) (728/1000) (743/1000) := by
  apply negative_panel (by norm_num) (box (by decide) (by decide) num728_30).2
    (box (by decide) (by decide) num743_60).1
    (box (by decide) (by decide) num743_31).1
    (box (by decide) (by decide) num728_61).2 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem right743 : On (fun x => stat x < 0) (743/1000) (764/1000) := by
  apply negative_panel (by norm_num) (box (by decide) (by decide) num743_30).2
    (box (by decide) (by decide) num764_60).1
    (box (by decide) (by decide) num764_31).1
    (box (by decide) (by decide) num743_61).2 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem right764 : On (fun x => stat x < 0) (764/1000) (793/1000) := by
  apply negative_panel (by norm_num) (box (by decide) (by decide) num764_30).2
    (box (by decide) (by decide) num793_60).1
    (box (by decide) (by decide) num793_31).1
    (box (by decide) (by decide) num764_61).2 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem right793 : On (fun x => stat x < 0) (793/1000) (838/1000) := by
  apply negative_panel (by norm_num) (box (by decide) (by decide) num793_30).2
    (box (by decide) (by decide) num838_60).1
    (box (by decide) (by decide) num838_31).1
    (box (by decide) (by decide) num793_61).2 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem right838 : On (fun x => stat x < 0) (838/1000) (910/1000) := by
  apply negative_panel (by norm_num) (box (by decide) (by decide) num838_30).2
    (box (by decide) (by decide) num910_60).1
    (box (by decide) (by decide) num910_31).1
    (box (by decide) (by decide) num838_61).2 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem right910 : On (fun x => stat x < 0) (910/1000) (1043/1000) := by
  apply negative_panel (by norm_num) (box (by decide) (by decide) num910_30).2
    (box (by decide) (by decide) num1043_60).1
    (box (by decide) (by decide) num1043_31).1
    (box (by decide) (by decide) num910_61).2 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem right : On (fun x => stat x < 0) (728/1000) (1043/1000) := by
  exact (On.join (On.join right728 (On.join right743 right764)) (On.join right793 (On.join right838 right910)))

theorem positive : 0 < stat (502/1000) := by
  apply positive_panel (by norm_num) (box (by decide) (by decide) num502_30).1
    (box (by decide) (by decide) num502_60).2
    (box (by decide) (by decide) num502_31).2
    (box (by decide) (by decide) num502_61).1 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem trial : axial (667/1000) < -(171/20) := by
  apply trial_panel (by norm_num) (box (by decide) (by decide) num667_30).1
    (box (by decide) (by decide) num667_60).2 <;>
    norm_num [lower, upper, tail, Exact.grid, min_def]

theorem smallBound : (4*(80/1000:ℝ))^6 * M 3 0 (80/1000)^2 < 4*(171/20) := by
  have h := (box (by decide) (by decide) num80_30).2
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (M_nn _ _ (by norm_num)) h 2) (by norm_num))
  norm_num [lower, upper, tail, Exact.grid, min_def]

theorem largeBound : M 3 0 (1043/1000)^2 < 12*(171/20) := by
  have h := (box (by decide) (by decide) num1043_30).2
  apply lt_of_le_of_lt (pow_le_pow_left₀ (M_nn _ _ (by norm_num)) h 2)
  norm_num [lower, upper, tail, Exact.grid, min_def]

end LJ.AxialCert
