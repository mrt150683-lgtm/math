import Split
namespace Runs

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem base_root : checkH [] = true := by decide +kernel

private theorem base_1 : checkH [1] = true := by decide +kernel

private theorem base_1_1 : checkH [1, 1] = true := by decide +kernel

private theorem base_1_1_1 : checkH [1, 1, 1] = true := by decide +kernel

private theorem base_1_1_1_1 : checkH [1, 1, 1, 1] = true := by decide +kernel

private theorem base_1_1_1_1_1 : checkH [1, 1, 1, 1, 1] = true := by decide +kernel

private theorem base_1_1_1_1_1_1 : checkH [1, 1, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_1_1_1_1_1_1 : treeH 5 1 [1, 1, 1, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_2_1_1_1_1_1_1 : treeH 5 0 [2, 1, 1, 1, 1, 1, 1] = true := by decide +kernel

private theorem base_2_1_1_1_1_1 : checkH [2, 1, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_2_1_1_1_1_1 : treeH 5 0 [1, 2, 1, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_3_1_1_1_1_1 : treeH 6 0 [3, 1, 1, 1, 1, 1] = true := by decide +kernel

private theorem base_2_1_1_1_1 : checkH [2, 1, 1, 1, 1] = true := by decide +kernel

private theorem base_1_2_1_1_1_1 : checkH [1, 2, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_1_2_1_1_1_1 : treeH 5 0 [1, 1, 2, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_2_2_1_1_1_1 : treeH 6 0 [2, 2, 1, 1, 1, 1] = true := by decide +kernel

private theorem base_3_1_1_1_1 : checkH [3, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_3_1_1_1_1 : treeH 6 0 [1, 3, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_4_1_1_1_1 : treeH 7 1 [4, 1, 1, 1, 1] = true := by decide +kernel

private theorem branch_5_1_1_1_1 : treeH 7 0 [5, 1, 1, 1, 1] = true := by decide +kernel

private theorem base_2_1_1_1 : checkH [2, 1, 1, 1] = true := by decide +kernel

private theorem base_1_2_1_1_1 : checkH [1, 2, 1, 1, 1] = true := by decide +kernel

private theorem base_1_1_2_1_1_1 : checkH [1, 1, 2, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_1_1_2_1_1_1 : treeH 5 0 [1, 1, 1, 2, 1, 1, 1] = true := by decide +kernel

private theorem branch_2_1_2_1_1_1 : treeH 6 0 [2, 1, 2, 1, 1, 1] = true := by decide +kernel

private theorem base_2_2_1_1_1 : checkH [2, 2, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_2_2_1_1_1 : treeH 6 0 [1, 2, 2, 1, 1, 1] = true := by decide +kernel

private theorem branch_3_2_1_1_1 : treeH 7 1 [3, 2, 1, 1, 1] = true := by decide +kernel

private theorem branch_4_2_1_1_1 : treeH 7 0 [4, 2, 1, 1, 1] = true := by decide +kernel

private theorem base_3_1_1_1 : checkH [3, 1, 1, 1] = true := by decide +kernel

private theorem base_1_3_1_1_1 : checkH [1, 3, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_1_3_1_1_1 : treeH 6 0 [1, 1, 3, 1, 1, 1] = true := by decide +kernel

private theorem branch_2_3_1_1_1 : treeH 7 1 [2, 3, 1, 1, 1] = true := by decide +kernel

private theorem branch_3_3_1_1_1 : treeH 7 0 [3, 3, 1, 1, 1] = true := by decide +kernel

private theorem base_4_1_1_1 : checkH [4, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_4_1_1_1 : treeH 7 1 [1, 4, 1, 1, 1] = true := by decide +kernel

private theorem branch_2_4_1_1_1 : treeH 7 0 [2, 4, 1, 1, 1] = true := by decide +kernel

private theorem base_5_1_1_1 : checkH [5, 1, 1, 1] = true := by decide +kernel

private theorem branch_1_5_1_1_1 : treeH 7 0 [1, 5, 1, 1, 1] = true := by decide +kernel

private theorem branch_6_1_1_1 : treeH 8 0 [6, 1, 1, 1] = true := by decide +kernel

private theorem base_2_1_1 : checkH [2, 1, 1] = true := by decide +kernel

private theorem base_1_2_1_1 : checkH [1, 2, 1, 1] = true := by decide +kernel

private theorem base_1_1_2_1_1 : checkH [1, 1, 2, 1, 1] = true := by decide +kernel

private theorem base_1_1_1_2_1_1 : checkH [1, 1, 1, 2, 1, 1] = true := by decide +kernel

private theorem branch_1_1_1_1_2_1_1 : treeH 5 0 [1, 1, 1, 1, 2, 1, 1] = true := by decide +kernel

private theorem branch_2_1_1_2_1_1 : treeH 6 0 [2, 1, 1, 2, 1, 1] = true := by decide +kernel

private theorem base_2_1_2_1_1 : checkH [2, 1, 2, 1, 1] = true := by decide +kernel

private theorem branch_1_2_1_2_1_1 : treeH 6 0 [1, 2, 1, 2, 1, 1] = true := by decide +kernel

private theorem branch_3_1_2_1_1 : treeH 7 1 [3, 1, 2, 1, 1] = true := by decide +kernel

private theorem branch_4_1_2_1_1 : treeH 7 0 [4, 1, 2, 1, 1] = true := by decide +kernel

private theorem base_2_2_1_1 : checkH [2, 2, 1, 1] = true := by decide +kernel

private theorem base_1_2_2_1_1 : checkH [1, 2, 2, 1, 1] = true := by decide +kernel

private theorem branch_1_1_2_2_1_1 : treeH 6 0 [1, 1, 2, 2, 1, 1] = true := by decide +kernel

private theorem branch_2_2_2_1_1 : treeH 7 1 [2, 2, 2, 1, 1] = true := by decide +kernel

private theorem branch_3_2_2_1_1 : treeH 7 0 [3, 2, 2, 1, 1] = true := by decide +kernel

private theorem base_3_2_1_1 : checkH [3, 2, 1, 1] = true := by decide +kernel

private theorem branch_1_3_2_1_1 : treeH 7 1 [1, 3, 2, 1, 1] = true := by decide +kernel

private theorem branch_2_3_2_1_1 : treeH 7 0 [2, 3, 2, 1, 1] = true := by decide +kernel

private theorem base_4_2_1_1 : checkH [4, 2, 1, 1] = true := by decide +kernel

private theorem branch_1_4_2_1_1 : treeH 7 0 [1, 4, 2, 1, 1] = true := by decide +kernel

private theorem branch_5_2_1_1 : treeH 8 0 [5, 2, 1, 1] = true := by decide +kernel

private theorem base_3_1_1 : checkH [3, 1, 1] = true := by decide +kernel

private theorem base_1_3_1_1 : checkH [1, 3, 1, 1] = true := by decide +kernel

private theorem base_1_1_3_1_1 : checkH [1, 1, 3, 1, 1] = true := by decide +kernel

private theorem branch_1_1_1_3_1_1 : treeH 6 0 [1, 1, 1, 3, 1, 1] = true := by decide +kernel

private theorem branch_2_1_3_1_1 : treeH 7 1 [2, 1, 3, 1, 1] = true := by decide +kernel

private theorem branch_3_1_3_1_1 : treeH 7 0 [3, 1, 3, 1, 1] = true := by decide +kernel

private theorem base_2_3_1_1 : checkH [2, 3, 1, 1] = true := by decide +kernel

private theorem branch_1_2_3_1_1 : treeH 7 1 [1, 2, 3, 1, 1] = true := by decide +kernel

private theorem branch_2_2_3_1_1 : treeH 7 0 [2, 2, 3, 1, 1] = true := by decide +kernel

private theorem base_3_3_1_1 : checkH [3, 3, 1, 1] = true := by decide +kernel

private theorem branch_1_3_3_1_1 : treeH 7 0 [1, 3, 3, 1, 1] = true := by decide +kernel

private theorem branch_4_3_1_1 : treeH 8 0 [4, 3, 1, 1] = true := by decide +kernel

private theorem base_4_1_1 : checkH [4, 1, 1] = true := by decide +kernel

private theorem base_1_4_1_1 : checkH [1, 4, 1, 1] = true := by decide +kernel

private theorem branch_1_1_4_1_1 : treeH 7 1 [1, 1, 4, 1, 1] = true := by decide +kernel

private theorem branch_2_1_4_1_1 : treeH 7 0 [2, 1, 4, 1, 1] = true := by decide +kernel

private theorem base_2_4_1_1 : checkH [2, 4, 1, 1] = true := by decide +kernel

private theorem branch_1_2_4_1_1 : treeH 7 0 [1, 2, 4, 1, 1] = true := by decide +kernel

private theorem branch_3_4_1_1 : treeH 8 0 [3, 4, 1, 1] = true := by decide +kernel

private theorem base_5_1_1 : checkH [5, 1, 1] = true := by decide +kernel

private theorem base_1_5_1_1 : checkH [1, 5, 1, 1] = true := by decide +kernel

private theorem branch_1_1_5_1_1 : treeH 7 0 [1, 1, 5, 1, 1] = true := by decide +kernel

private theorem branch_2_5_1_1 : treeH 8 0 [2, 5, 1, 1] = true := by decide +kernel

private theorem base_6_1_1 : checkH [6, 1, 1] = true := by decide +kernel

private theorem branch_1_6_1_1 : treeH 8 0 [1, 6, 1, 1] = true := by decide +kernel

private theorem branch_7_1_1 : treeH 9 1 [7, 1, 1] = true := by decide +kernel

private theorem branch_8_1_1 : treeH 9 0 [8, 1, 1] = true := by decide +kernel

private theorem base_2_1 : checkH [2, 1] = true := by decide +kernel

private theorem base_1_2_1 : checkH [1, 2, 1] = true := by decide +kernel

private theorem base_1_1_2_1 : checkH [1, 1, 2, 1] = true := by decide +kernel

private theorem base_1_1_1_2_1 : checkH [1, 1, 1, 2, 1] = true := by decide +kernel

private theorem base_1_1_1_1_2_1 : checkH [1, 1, 1, 1, 2, 1] = true := by decide +kernel

private theorem branch_1_1_1_1_1_2_1 : treeH 5 0 [1, 1, 1, 1, 1, 2, 1] = true := by decide +kernel

private theorem branch_2_1_1_1_2_1 : treeH 6 0 [2, 1, 1, 1, 2, 1] = true := by decide +kernel

private theorem base_2_1_1_2_1 : checkH [2, 1, 1, 2, 1] = true := by decide +kernel

private theorem branch_1_2_1_1_2_1 : treeH 6 0 [1, 2, 1, 1, 2, 1] = true := by decide +kernel

private theorem branch_3_1_1_2_1 : treeH 7 1 [3, 1, 1, 2, 1] = true := by decide +kernel

private theorem branch_4_1_1_2_1 : treeH 7 0 [4, 1, 1, 2, 1] = true := by decide +kernel

private theorem base_2_1_2_1 : checkH [2, 1, 2, 1] = true := by decide +kernel

private theorem base_1_2_1_2_1 : checkH [1, 2, 1, 2, 1] = true := by decide +kernel

private theorem branch_1_1_2_1_2_1 : treeH 6 0 [1, 1, 2, 1, 2, 1] = true := by decide +kernel

private theorem branch_2_2_1_2_1 : treeH 7 1 [2, 2, 1, 2, 1] = true := by decide +kernel

private theorem branch_3_2_1_2_1 : treeH 7 0 [3, 2, 1, 2, 1] = true := by decide +kernel

private theorem base_3_1_2_1 : checkH [3, 1, 2, 1] = true := by decide +kernel

private theorem branch_1_3_1_2_1 : treeH 7 1 [1, 3, 1, 2, 1] = true := by decide +kernel

private theorem branch_2_3_1_2_1 : treeH 7 0 [2, 3, 1, 2, 1] = true := by decide +kernel

private theorem base_4_1_2_1 : checkH [4, 1, 2, 1] = true := by decide +kernel

private theorem branch_1_4_1_2_1 : treeH 7 0 [1, 4, 1, 2, 1] = true := by decide +kernel

private theorem branch_5_1_2_1 : treeH 8 0 [5, 1, 2, 1] = true := by decide +kernel

private theorem base_2_2_1 : checkH [2, 2, 1] = true := by decide +kernel

private theorem base_1_2_2_1 : checkH [1, 2, 2, 1] = true := by decide +kernel

private theorem base_1_1_2_2_1 : checkH [1, 1, 2, 2, 1] = true := by decide +kernel

private theorem branch_1_1_1_2_2_1 : treeH 6 0 [1, 1, 1, 2, 2, 1] = true := by decide +kernel

private theorem branch_2_1_2_2_1 : treeH 7 1 [2, 1, 2, 2, 1] = true := by decide +kernel

private theorem branch_3_1_2_2_1 : treeH 7 0 [3, 1, 2, 2, 1] = true := by decide +kernel

private theorem base_2_2_2_1 : checkH [2, 2, 2, 1] = true := by decide +kernel

private theorem branch_1_2_2_2_1 : treeH 7 1 [1, 2, 2, 2, 1] = true := by decide +kernel

private theorem branch_2_2_2_2_1 : treeH 7 0 [2, 2, 2, 2, 1] = true := by decide +kernel

private theorem base_3_2_2_1 : checkH [3, 2, 2, 1] = true := by decide +kernel

private theorem branch_1_3_2_2_1 : treeH 7 0 [1, 3, 2, 2, 1] = true := by decide +kernel

private theorem branch_4_2_2_1 : treeH 8 0 [4, 2, 2, 1] = true := by decide +kernel

private theorem base_3_2_1 : checkH [3, 2, 1] = true := by decide +kernel

private theorem base_1_3_2_1 : checkH [1, 3, 2, 1] = true := by decide +kernel

private theorem branch_1_1_3_2_1 : treeH 7 1 [1, 1, 3, 2, 1] = true := by decide +kernel

private theorem branch_2_1_3_2_1 : treeH 7 0 [2, 1, 3, 2, 1] = true := by decide +kernel

private theorem base_2_3_2_1 : checkH [2, 3, 2, 1] = true := by decide +kernel

private theorem branch_1_2_3_2_1 : treeH 7 0 [1, 2, 3, 2, 1] = true := by decide +kernel

private theorem branch_3_3_2_1 : treeH 8 0 [3, 3, 2, 1] = true := by decide +kernel

private theorem base_4_2_1 : checkH [4, 2, 1] = true := by decide +kernel

private theorem base_1_4_2_1 : checkH [1, 4, 2, 1] = true := by decide +kernel

private theorem branch_1_1_4_2_1 : treeH 7 0 [1, 1, 4, 2, 1] = true := by decide +kernel

private theorem branch_2_4_2_1 : treeH 8 0 [2, 4, 2, 1] = true := by decide +kernel

private theorem base_5_2_1 : checkH [5, 2, 1] = true := by decide +kernel

private theorem branch_1_5_2_1 : treeH 8 0 [1, 5, 2, 1] = true := by decide +kernel

private theorem branch_6_2_1 : treeH 9 1 [6, 2, 1] = true := by decide +kernel

private theorem branch_7_2_1 : treeH 9 0 [7, 2, 1] = true := by decide +kernel

private theorem base_3_1 : checkH [3, 1] = true := by decide +kernel

private theorem base_1_3_1 : checkH [1, 3, 1] = true := by decide +kernel

private theorem base_1_1_3_1 : checkH [1, 1, 3, 1] = true := by decide +kernel

private theorem base_1_1_1_3_1 : checkH [1, 1, 1, 3, 1] = true := by decide +kernel

private theorem branch_1_1_1_1_3_1 : treeH 6 0 [1, 1, 1, 1, 3, 1] = true := by decide +kernel

private theorem branch_2_1_1_3_1 : treeH 7 1 [2, 1, 1, 3, 1] = true := by decide +kernel

private theorem branch_3_1_1_3_1 : treeH 7 0 [3, 1, 1, 3, 1] = true := by decide +kernel

private theorem base_2_1_3_1 : checkH [2, 1, 3, 1] = true := by decide +kernel

private theorem branch_1_2_1_3_1 : treeH 7 1 [1, 2, 1, 3, 1] = true := by decide +kernel

private theorem branch_2_2_1_3_1 : treeH 7 0 [2, 2, 1, 3, 1] = true := by decide +kernel

private theorem base_3_1_3_1 : checkH [3, 1, 3, 1] = true := by decide +kernel

private theorem branch_1_3_1_3_1 : treeH 7 0 [1, 3, 1, 3, 1] = true := by decide +kernel

private theorem branch_4_1_3_1 : treeH 8 0 [4, 1, 3, 1] = true := by decide +kernel

private theorem base_2_3_1 : checkH [2, 3, 1] = true := by decide +kernel

private theorem base_1_2_3_1 : checkH [1, 2, 3, 1] = true := by decide +kernel

private theorem branch_1_1_2_3_1 : treeH 7 1 [1, 1, 2, 3, 1] = true := by decide +kernel

private theorem branch_2_1_2_3_1 : treeH 7 0 [2, 1, 2, 3, 1] = true := by decide +kernel

private theorem base_2_2_3_1 : checkH [2, 2, 3, 1] = true := by decide +kernel

private theorem branch_1_2_2_3_1 : treeH 7 0 [1, 2, 2, 3, 1] = true := by decide +kernel

private theorem branch_3_2_3_1 : treeH 8 0 [3, 2, 3, 1] = true := by decide +kernel

private theorem base_3_3_1 : checkH [3, 3, 1] = true := by decide +kernel

private theorem base_1_3_3_1 : checkH [1, 3, 3, 1] = true := by decide +kernel

private theorem branch_1_1_3_3_1 : treeH 7 0 [1, 1, 3, 3, 1] = true := by decide +kernel

private theorem branch_2_3_3_1 : treeH 8 0 [2, 3, 3, 1] = true := by decide +kernel

private theorem base_4_3_1 : checkH [4, 3, 1] = true := by decide +kernel

private theorem branch_1_4_3_1 : treeH 8 0 [1, 4, 3, 1] = true := by decide +kernel

private theorem branch_5_3_1 : treeH 9 1 [5, 3, 1] = true := by decide +kernel

private theorem branch_6_3_1 : treeH 9 0 [6, 3, 1] = true := by decide +kernel

private theorem base_4_1 : checkH [4, 1] = true := by decide +kernel

private theorem base_1_4_1 : checkH [1, 4, 1] = true := by decide +kernel

private theorem base_1_1_4_1 : checkH [1, 1, 4, 1] = true := by decide +kernel

private theorem branch_1_1_1_4_1 : treeH 7 1 [1, 1, 1, 4, 1] = true := by decide +kernel

private theorem branch_2_1_1_4_1 : treeH 7 0 [2, 1, 1, 4, 1] = true := by decide +kernel

private theorem base_2_1_4_1 : checkH [2, 1, 4, 1] = true := by decide +kernel

private theorem branch_1_2_1_4_1 : treeH 7 0 [1, 2, 1, 4, 1] = true := by decide +kernel

private theorem branch_3_1_4_1 : treeH 8 0 [3, 1, 4, 1] = true := by decide +kernel

private theorem base_2_4_1 : checkH [2, 4, 1] = true := by decide +kernel

private theorem base_1_2_4_1 : checkH [1, 2, 4, 1] = true := by decide +kernel

private theorem branch_1_1_2_4_1 : treeH 7 0 [1, 1, 2, 4, 1] = true := by decide +kernel

private theorem branch_2_2_4_1 : treeH 8 0 [2, 2, 4, 1] = true := by decide +kernel

private theorem base_3_4_1 : checkH [3, 4, 1] = true := by decide +kernel

private theorem branch_1_3_4_1 : treeH 8 0 [1, 3, 4, 1] = true := by decide +kernel

private theorem branch_4_4_1 : treeH 9 1 [4, 4, 1] = true := by decide +kernel

private theorem branch_5_4_1 : treeH 9 0 [5, 4, 1] = true := by decide +kernel

private theorem base_5_1 : checkH [5, 1] = true := by decide +kernel

private theorem base_1_5_1 : checkH [1, 5, 1] = true := by decide +kernel

private theorem base_1_1_5_1 : checkH [1, 1, 5, 1] = true := by decide +kernel

private theorem branch_1_1_1_5_1 : treeH 7 0 [1, 1, 1, 5, 1] = true := by decide +kernel

private theorem branch_2_1_5_1 : treeH 8 0 [2, 1, 5, 1] = true := by decide +kernel

private theorem base_2_5_1 : checkH [2, 5, 1] = true := by decide +kernel

private theorem branch_1_2_5_1 : treeH 8 0 [1, 2, 5, 1] = true := by decide +kernel

private theorem branch_3_5_1 : treeH 9 1 [3, 5, 1] = true := by decide +kernel

private theorem branch_4_5_1 : treeH 9 0 [4, 5, 1] = true := by decide +kernel

private theorem base_6_1 : checkH [6, 1] = true := by decide +kernel

private theorem base_1_6_1 : checkH [1, 6, 1] = true := by decide +kernel

private theorem branch_1_1_6_1 : treeH 8 0 [1, 1, 6, 1] = true := by decide +kernel

private theorem branch_2_6_1 : treeH 9 1 [2, 6, 1] = true := by decide +kernel

private theorem branch_3_6_1 : treeH 9 0 [3, 6, 1] = true := by decide +kernel

private theorem base_7_1 : checkH [7, 1] = true := by decide +kernel

private theorem branch_1_7_1 : treeH 9 1 [1, 7, 1] = true := by decide +kernel

private theorem branch_2_7_1 : treeH 9 0 [2, 7, 1] = true := by decide +kernel

private theorem base_8_1 : checkH [8, 1] = true := by decide +kernel

private theorem branch_1_8_1 : treeH 9 0 [1, 8, 1] = true := by decide +kernel

private theorem branch_9_1 : treeH 10 0 [9, 1] = true := by decide +kernel

private theorem base_2 : checkH [2] = true := by decide +kernel

private theorem base_1_2 : checkH [1, 2] = true := by decide +kernel

private theorem base_1_1_2 : checkH [1, 1, 2] = true := by decide +kernel

private theorem base_1_1_1_2 : checkH [1, 1, 1, 2] = true := by decide +kernel

private theorem base_1_1_1_1_2 : checkH [1, 1, 1, 1, 2] = true := by decide +kernel

private theorem base_1_1_1_1_1_2 : checkH [1, 1, 1, 1, 1, 2] = true := by decide +kernel

private theorem branch_1_1_1_1_1_1_2 : treeH 5 0 [1, 1, 1, 1, 1, 1, 2] = true := by decide +kernel

private theorem branch_2_1_1_1_1_2 : treeH 6 0 [2, 1, 1, 1, 1, 2] = true := by decide +kernel

private theorem base_2_1_1_1_2 : checkH [2, 1, 1, 1, 2] = true := by decide +kernel

private theorem branch_1_2_1_1_1_2 : treeH 6 0 [1, 2, 1, 1, 1, 2] = true := by decide +kernel

private theorem branch_3_1_1_1_2 : treeH 7 1 [3, 1, 1, 1, 2] = true := by decide +kernel

private theorem branch_4_1_1_1_2 : treeH 7 0 [4, 1, 1, 1, 2] = true := by decide +kernel

private theorem base_2_1_1_2 : checkH [2, 1, 1, 2] = true := by decide +kernel

private theorem base_1_2_1_1_2 : checkH [1, 2, 1, 1, 2] = true := by decide +kernel

private theorem branch_1_1_2_1_1_2 : treeH 6 0 [1, 1, 2, 1, 1, 2] = true := by decide +kernel

private theorem branch_2_2_1_1_2 : treeH 7 1 [2, 2, 1, 1, 2] = true := by decide +kernel

private theorem branch_3_2_1_1_2 : treeH 7 0 [3, 2, 1, 1, 2] = true := by decide +kernel

private theorem base_3_1_1_2 : checkH [3, 1, 1, 2] = true := by decide +kernel

private theorem branch_1_3_1_1_2 : treeH 7 1 [1, 3, 1, 1, 2] = true := by decide +kernel

private theorem branch_2_3_1_1_2 : treeH 7 0 [2, 3, 1, 1, 2] = true := by decide +kernel

private theorem base_4_1_1_2 : checkH [4, 1, 1, 2] = true := by decide +kernel

private theorem branch_1_4_1_1_2 : treeH 7 0 [1, 4, 1, 1, 2] = true := by decide +kernel

private theorem branch_5_1_1_2 : treeH 8 0 [5, 1, 1, 2] = true := by decide +kernel

private theorem base_2_1_2 : checkH [2, 1, 2] = true := by decide +kernel

private theorem base_1_2_1_2 : checkH [1, 2, 1, 2] = true := by decide +kernel

private theorem base_1_1_2_1_2 : checkH [1, 1, 2, 1, 2] = true := by decide +kernel

private theorem branch_1_1_1_2_1_2 : treeH 6 0 [1, 1, 1, 2, 1, 2] = true := by decide +kernel

private theorem branch_2_1_2_1_2 : treeH 7 1 [2, 1, 2, 1, 2] = true := by decide +kernel

private theorem branch_3_1_2_1_2 : treeH 7 0 [3, 1, 2, 1, 2] = true := by decide +kernel

private theorem base_2_2_1_2 : checkH [2, 2, 1, 2] = true := by decide +kernel

private theorem branch_1_2_2_1_2 : treeH 7 1 [1, 2, 2, 1, 2] = true := by decide +kernel

private theorem branch_2_2_2_1_2 : treeH 7 0 [2, 2, 2, 1, 2] = true := by decide +kernel

private theorem base_3_2_1_2 : checkH [3, 2, 1, 2] = true := by decide +kernel

private theorem branch_1_3_2_1_2 : treeH 7 0 [1, 3, 2, 1, 2] = true := by decide +kernel

private theorem branch_4_2_1_2 : treeH 8 0 [4, 2, 1, 2] = true := by decide +kernel

private theorem base_3_1_2 : checkH [3, 1, 2] = true := by decide +kernel

private theorem base_1_3_1_2 : checkH [1, 3, 1, 2] = true := by decide +kernel

private theorem branch_1_1_3_1_2 : treeH 7 1 [1, 1, 3, 1, 2] = true := by decide +kernel

private theorem branch_2_1_3_1_2 : treeH 7 0 [2, 1, 3, 1, 2] = true := by decide +kernel

private theorem base_2_3_1_2 : checkH [2, 3, 1, 2] = true := by decide +kernel

private theorem branch_1_2_3_1_2 : treeH 7 0 [1, 2, 3, 1, 2] = true := by decide +kernel

private theorem branch_3_3_1_2 : treeH 8 0 [3, 3, 1, 2] = true := by decide +kernel

private theorem base_4_1_2 : checkH [4, 1, 2] = true := by decide +kernel

private theorem base_1_4_1_2 : checkH [1, 4, 1, 2] = true := by decide +kernel

private theorem branch_1_1_4_1_2 : treeH 7 0 [1, 1, 4, 1, 2] = true := by decide +kernel

private theorem branch_2_4_1_2 : treeH 8 0 [2, 4, 1, 2] = true := by decide +kernel

private theorem base_5_1_2 : checkH [5, 1, 2] = true := by decide +kernel

private theorem branch_1_5_1_2 : treeH 8 0 [1, 5, 1, 2] = true := by decide +kernel

private theorem branch_6_1_2 : treeH 9 1 [6, 1, 2] = true := by decide +kernel

private theorem branch_7_1_2 : treeH 9 0 [7, 1, 2] = true := by decide +kernel

private theorem base_2_2 : checkH [2, 2] = true := by decide +kernel

private theorem base_1_2_2 : checkH [1, 2, 2] = true := by decide +kernel

private theorem base_1_1_2_2 : checkH [1, 1, 2, 2] = true := by decide +kernel

private theorem base_1_1_1_2_2 : checkH [1, 1, 1, 2, 2] = true := by decide +kernel

private theorem branch_1_1_1_1_2_2 : treeH 6 0 [1, 1, 1, 1, 2, 2] = true := by decide +kernel

private theorem branch_2_1_1_2_2 : treeH 7 1 [2, 1, 1, 2, 2] = true := by decide +kernel

private theorem branch_3_1_1_2_2 : treeH 7 0 [3, 1, 1, 2, 2] = true := by decide +kernel

private theorem base_2_1_2_2 : checkH [2, 1, 2, 2] = true := by decide +kernel

private theorem branch_1_2_1_2_2 : treeH 7 1 [1, 2, 1, 2, 2] = true := by decide +kernel

private theorem branch_2_2_1_2_2 : treeH 7 0 [2, 2, 1, 2, 2] = true := by decide +kernel

private theorem base_3_1_2_2 : checkH [3, 1, 2, 2] = true := by decide +kernel

private theorem branch_1_3_1_2_2 : treeH 7 0 [1, 3, 1, 2, 2] = true := by decide +kernel

private theorem branch_4_1_2_2 : treeH 8 0 [4, 1, 2, 2] = true := by decide +kernel

private theorem base_2_2_2 : checkH [2, 2, 2] = true := by decide +kernel

private theorem base_1_2_2_2 : checkH [1, 2, 2, 2] = true := by decide +kernel

private theorem branch_1_1_2_2_2 : treeH 7 1 [1, 1, 2, 2, 2] = true := by decide +kernel

private theorem branch_2_1_2_2_2 : treeH 7 0 [2, 1, 2, 2, 2] = true := by decide +kernel

private theorem base_2_2_2_2 : checkH [2, 2, 2, 2] = true := by decide +kernel

private theorem branch_1_2_2_2_2 : treeH 7 0 [1, 2, 2, 2, 2] = true := by decide +kernel

private theorem branch_3_2_2_2 : treeH 8 0 [3, 2, 2, 2] = true := by decide +kernel

private theorem base_3_2_2 : checkH [3, 2, 2] = true := by decide +kernel

private theorem base_1_3_2_2 : checkH [1, 3, 2, 2] = true := by decide +kernel

private theorem branch_1_1_3_2_2 : treeH 7 0 [1, 1, 3, 2, 2] = true := by decide +kernel

private theorem branch_2_3_2_2 : treeH 8 0 [2, 3, 2, 2] = true := by decide +kernel

private theorem base_4_2_2 : checkH [4, 2, 2] = true := by decide +kernel

private theorem branch_1_4_2_2 : treeH 8 0 [1, 4, 2, 2] = true := by decide +kernel

private theorem branch_5_2_2 : treeH 9 1 [5, 2, 2] = true := by decide +kernel

private theorem branch_6_2_2 : treeH 9 0 [6, 2, 2] = true := by decide +kernel

private theorem base_3_2 : checkH [3, 2] = true := by decide +kernel

private theorem base_1_3_2 : checkH [1, 3, 2] = true := by decide +kernel

private theorem base_1_1_3_2 : checkH [1, 1, 3, 2] = true := by decide +kernel

private theorem branch_1_1_1_3_2 : treeH 7 1 [1, 1, 1, 3, 2] = true := by decide +kernel

private theorem branch_2_1_1_3_2 : treeH 7 0 [2, 1, 1, 3, 2] = true := by decide +kernel

private theorem base_2_1_3_2 : checkH [2, 1, 3, 2] = true := by decide +kernel

private theorem branch_1_2_1_3_2 : treeH 7 0 [1, 2, 1, 3, 2] = true := by decide +kernel

private theorem branch_3_1_3_2 : treeH 8 0 [3, 1, 3, 2] = true := by decide +kernel

private theorem base_2_3_2 : checkH [2, 3, 2] = true := by decide +kernel

private theorem base_1_2_3_2 : checkH [1, 2, 3, 2] = true := by decide +kernel

private theorem branch_1_1_2_3_2 : treeH 7 0 [1, 1, 2, 3, 2] = true := by decide +kernel

private theorem branch_2_2_3_2 : treeH 8 0 [2, 2, 3, 2] = true := by decide +kernel

private theorem base_3_3_2 : checkH [3, 3, 2] = true := by decide +kernel

private theorem branch_1_3_3_2 : treeH 8 0 [1, 3, 3, 2] = true := by decide +kernel

private theorem branch_4_3_2 : treeH 9 1 [4, 3, 2] = true := by decide +kernel

private theorem branch_5_3_2 : treeH 9 0 [5, 3, 2] = true := by decide +kernel

private theorem base_4_2 : checkH [4, 2] = true := by decide +kernel

private theorem base_1_4_2 : checkH [1, 4, 2] = true := by decide +kernel

private theorem base_1_1_4_2 : checkH [1, 1, 4, 2] = true := by decide +kernel

private theorem branch_1_1_1_4_2 : treeH 7 0 [1, 1, 1, 4, 2] = true := by decide +kernel

private theorem branch_2_1_4_2 : treeH 8 0 [2, 1, 4, 2] = true := by decide +kernel

private theorem base_2_4_2 : checkH [2, 4, 2] = true := by decide +kernel

private theorem branch_1_2_4_2 : treeH 8 0 [1, 2, 4, 2] = true := by decide +kernel

private theorem branch_3_4_2 : treeH 9 1 [3, 4, 2] = true := by decide +kernel

private theorem branch_4_4_2 : treeH 9 0 [4, 4, 2] = true := by decide +kernel

private theorem base_5_2 : checkH [5, 2] = true := by decide +kernel

private theorem base_1_5_2 : checkH [1, 5, 2] = true := by decide +kernel

private theorem branch_1_1_5_2 : treeH 8 0 [1, 1, 5, 2] = true := by decide +kernel

private theorem branch_2_5_2 : treeH 9 1 [2, 5, 2] = true := by decide +kernel

private theorem branch_3_5_2 : treeH 9 0 [3, 5, 2] = true := by decide +kernel

private theorem base_6_2 : checkH [6, 2] = true := by decide +kernel

private theorem branch_1_6_2 : treeH 9 1 [1, 6, 2] = true := by decide +kernel

private theorem branch_2_6_2 : treeH 9 0 [2, 6, 2] = true := by decide +kernel

private theorem base_7_2 : checkH [7, 2] = true := by decide +kernel

private theorem branch_1_7_2 : treeH 9 0 [1, 7, 2] = true := by decide +kernel

private theorem branch_8_2 : treeH 10 0 [8, 2] = true := by decide +kernel

private theorem base_3 : checkH [3] = true := by decide +kernel

private theorem base_1_3 : checkH [1, 3] = true := by decide +kernel

private theorem base_1_1_3 : checkH [1, 1, 3] = true := by decide +kernel

private theorem base_1_1_1_3 : checkH [1, 1, 1, 3] = true := by decide +kernel

private theorem base_1_1_1_1_3 : checkH [1, 1, 1, 1, 3] = true := by decide +kernel

private theorem branch_1_1_1_1_1_3 : treeH 6 0 [1, 1, 1, 1, 1, 3] = true := by decide +kernel

private theorem branch_2_1_1_1_3 : treeH 7 1 [2, 1, 1, 1, 3] = true := by decide +kernel

private theorem branch_3_1_1_1_3 : treeH 7 0 [3, 1, 1, 1, 3] = true := by decide +kernel

private theorem base_2_1_1_3 : checkH [2, 1, 1, 3] = true := by decide +kernel

private theorem branch_1_2_1_1_3 : treeH 7 1 [1, 2, 1, 1, 3] = true := by decide +kernel

private theorem branch_2_2_1_1_3 : treeH 7 0 [2, 2, 1, 1, 3] = true := by decide +kernel

private theorem base_3_1_1_3 : checkH [3, 1, 1, 3] = true := by decide +kernel

private theorem branch_1_3_1_1_3 : treeH 7 0 [1, 3, 1, 1, 3] = true := by decide +kernel

private theorem branch_4_1_1_3 : treeH 8 0 [4, 1, 1, 3] = true := by decide +kernel

private theorem base_2_1_3 : checkH [2, 1, 3] = true := by decide +kernel

private theorem base_1_2_1_3 : checkH [1, 2, 1, 3] = true := by decide +kernel

private theorem branch_1_1_2_1_3 : treeH 7 1 [1, 1, 2, 1, 3] = true := by decide +kernel

private theorem branch_2_1_2_1_3 : treeH 7 0 [2, 1, 2, 1, 3] = true := by decide +kernel

private theorem base_2_2_1_3 : checkH [2, 2, 1, 3] = true := by decide +kernel

private theorem branch_1_2_2_1_3 : treeH 7 0 [1, 2, 2, 1, 3] = true := by decide +kernel

private theorem branch_3_2_1_3 : treeH 8 0 [3, 2, 1, 3] = true := by decide +kernel

private theorem base_3_1_3 : checkH [3, 1, 3] = true := by decide +kernel

private theorem base_1_3_1_3 : checkH [1, 3, 1, 3] = true := by decide +kernel

private theorem branch_1_1_3_1_3 : treeH 7 0 [1, 1, 3, 1, 3] = true := by decide +kernel

private theorem branch_2_3_1_3 : treeH 8 0 [2, 3, 1, 3] = true := by decide +kernel

private theorem base_4_1_3 : checkH [4, 1, 3] = true := by decide +kernel

private theorem branch_1_4_1_3 : treeH 8 0 [1, 4, 1, 3] = true := by decide +kernel

private theorem branch_5_1_3 : treeH 9 1 [5, 1, 3] = true := by decide +kernel

private theorem branch_6_1_3 : treeH 9 0 [6, 1, 3] = true := by decide +kernel

private theorem base_2_3 : checkH [2, 3] = true := by decide +kernel

private theorem base_1_2_3 : checkH [1, 2, 3] = true := by decide +kernel

private theorem base_1_1_2_3 : checkH [1, 1, 2, 3] = true := by decide +kernel

private theorem branch_1_1_1_2_3 : treeH 7 1 [1, 1, 1, 2, 3] = true := by decide +kernel

private theorem branch_2_1_1_2_3 : treeH 7 0 [2, 1, 1, 2, 3] = true := by decide +kernel

private theorem base_2_1_2_3 : checkH [2, 1, 2, 3] = true := by decide +kernel

private theorem branch_1_2_1_2_3 : treeH 7 0 [1, 2, 1, 2, 3] = true := by decide +kernel

private theorem branch_3_1_2_3 : treeH 8 0 [3, 1, 2, 3] = true := by decide +kernel

private theorem base_2_2_3 : checkH [2, 2, 3] = true := by decide +kernel

private theorem base_1_2_2_3 : checkH [1, 2, 2, 3] = true := by decide +kernel

private theorem branch_1_1_2_2_3 : treeH 7 0 [1, 1, 2, 2, 3] = true := by decide +kernel

private theorem branch_2_2_2_3 : treeH 8 0 [2, 2, 2, 3] = true := by decide +kernel

private theorem base_3_2_3 : checkH [3, 2, 3] = true := by decide +kernel

private theorem branch_1_3_2_3 : treeH 8 0 [1, 3, 2, 3] = true := by decide +kernel

private theorem branch_4_2_3 : treeH 9 1 [4, 2, 3] = true := by decide +kernel

private theorem branch_5_2_3 : treeH 9 0 [5, 2, 3] = true := by decide +kernel

private theorem base_3_3 : checkH [3, 3] = true := by decide +kernel

private theorem base_1_3_3 : checkH [1, 3, 3] = true := by decide +kernel

private theorem base_1_1_3_3 : checkH [1, 1, 3, 3] = true := by decide +kernel

private theorem branch_1_1_1_3_3 : treeH 7 0 [1, 1, 1, 3, 3] = true := by decide +kernel

private theorem branch_2_1_3_3 : treeH 8 0 [2, 1, 3, 3] = true := by decide +kernel

private theorem base_2_3_3 : checkH [2, 3, 3] = true := by decide +kernel

private theorem branch_1_2_3_3 : treeH 8 0 [1, 2, 3, 3] = true := by decide +kernel

private theorem branch_3_3_3 : treeH 9 1 [3, 3, 3] = true := by decide +kernel

private theorem branch_4_3_3 : treeH 9 0 [4, 3, 3] = true := by decide +kernel

private theorem base_4_3 : checkH [4, 3] = true := by decide +kernel

private theorem base_1_4_3 : checkH [1, 4, 3] = true := by decide +kernel

private theorem branch_1_1_4_3 : treeH 8 0 [1, 1, 4, 3] = true := by decide +kernel

private theorem branch_2_4_3 : treeH 9 1 [2, 4, 3] = true := by decide +kernel

private theorem branch_3_4_3 : treeH 9 0 [3, 4, 3] = true := by decide +kernel

private theorem base_5_3 : checkH [5, 3] = true := by decide +kernel

private theorem branch_1_5_3 : treeH 9 1 [1, 5, 3] = true := by decide +kernel

private theorem branch_2_5_3 : treeH 9 0 [2, 5, 3] = true := by decide +kernel

private theorem base_6_3 : checkH [6, 3] = true := by decide +kernel

private theorem branch_1_6_3 : treeH 9 0 [1, 6, 3] = true := by decide +kernel

private theorem branch_7_3 : treeH 10 0 [7, 3] = true := by decide +kernel

private theorem base_4 : checkH [4] = true := by decide +kernel

private theorem base_1_4 : checkH [1, 4] = true := by decide +kernel

private theorem base_1_1_4 : checkH [1, 1, 4] = true := by decide +kernel

private theorem base_1_1_1_4 : checkH [1, 1, 1, 4] = true := by decide +kernel

private theorem branch_1_1_1_1_4 : treeH 7 1 [1, 1, 1, 1, 4] = true := by decide +kernel

private theorem branch_2_1_1_1_4 : treeH 7 0 [2, 1, 1, 1, 4] = true := by decide +kernel

private theorem base_2_1_1_4 : checkH [2, 1, 1, 4] = true := by decide +kernel

private theorem branch_1_2_1_1_4 : treeH 7 0 [1, 2, 1, 1, 4] = true := by decide +kernel

private theorem branch_3_1_1_4 : treeH 8 0 [3, 1, 1, 4] = true := by decide +kernel

private theorem base_2_1_4 : checkH [2, 1, 4] = true := by decide +kernel

private theorem base_1_2_1_4 : checkH [1, 2, 1, 4] = true := by decide +kernel

private theorem branch_1_1_2_1_4 : treeH 7 0 [1, 1, 2, 1, 4] = true := by decide +kernel

private theorem branch_2_2_1_4 : treeH 8 0 [2, 2, 1, 4] = true := by decide +kernel

private theorem base_3_1_4 : checkH [3, 1, 4] = true := by decide +kernel

private theorem branch_1_3_1_4 : treeH 8 0 [1, 3, 1, 4] = true := by decide +kernel

private theorem branch_4_1_4 : treeH 9 1 [4, 1, 4] = true := by decide +kernel

private theorem branch_5_1_4 : treeH 9 0 [5, 1, 4] = true := by decide +kernel

private theorem base_2_4 : checkH [2, 4] = true := by decide +kernel

private theorem base_1_2_4 : checkH [1, 2, 4] = true := by decide +kernel

private theorem base_1_1_2_4 : checkH [1, 1, 2, 4] = true := by decide +kernel

private theorem branch_1_1_1_2_4 : treeH 7 0 [1, 1, 1, 2, 4] = true := by decide +kernel

private theorem branch_2_1_2_4 : treeH 8 0 [2, 1, 2, 4] = true := by decide +kernel

private theorem base_2_2_4 : checkH [2, 2, 4] = true := by decide +kernel

private theorem branch_1_2_2_4 : treeH 8 0 [1, 2, 2, 4] = true := by decide +kernel

private theorem branch_3_2_4 : treeH 9 1 [3, 2, 4] = true := by decide +kernel

private theorem branch_4_2_4 : treeH 9 0 [4, 2, 4] = true := by decide +kernel

private theorem base_3_4 : checkH [3, 4] = true := by decide +kernel

private theorem base_1_3_4 : checkH [1, 3, 4] = true := by decide +kernel

private theorem branch_1_1_3_4 : treeH 8 0 [1, 1, 3, 4] = true := by decide +kernel

private theorem branch_2_3_4 : treeH 9 1 [2, 3, 4] = true := by decide +kernel

private theorem branch_3_3_4 : treeH 9 0 [3, 3, 4] = true := by decide +kernel

private theorem base_4_4 : checkH [4, 4] = true := by decide +kernel

private theorem branch_1_4_4 : treeH 9 1 [1, 4, 4] = true := by decide +kernel

private theorem branch_2_4_4 : treeH 9 0 [2, 4, 4] = true := by decide +kernel

private theorem base_5_4 : checkH [5, 4] = true := by decide +kernel

private theorem branch_1_5_4 : treeH 9 0 [1, 5, 4] = true := by decide +kernel

private theorem branch_6_4 : treeH 10 0 [6, 4] = true := by decide +kernel

private theorem base_5 : checkH [5] = true := by decide +kernel

private theorem base_1_5 : checkH [1, 5] = true := by decide +kernel

private theorem base_1_1_5 : checkH [1, 1, 5] = true := by decide +kernel

private theorem base_1_1_1_5 : checkH [1, 1, 1, 5] = true := by decide +kernel

private theorem branch_1_1_1_1_5 : treeH 7 0 [1, 1, 1, 1, 5] = true := by decide +kernel

private theorem branch_2_1_1_5 : treeH 8 0 [2, 1, 1, 5] = true := by decide +kernel

private theorem base_2_1_5 : checkH [2, 1, 5] = true := by decide +kernel

private theorem branch_1_2_1_5 : treeH 8 0 [1, 2, 1, 5] = true := by decide +kernel

private theorem branch_3_1_5 : treeH 9 1 [3, 1, 5] = true := by decide +kernel

private theorem branch_4_1_5 : treeH 9 0 [4, 1, 5] = true := by decide +kernel

private theorem base_2_5 : checkH [2, 5] = true := by decide +kernel

private theorem base_1_2_5 : checkH [1, 2, 5] = true := by decide +kernel

private theorem branch_1_1_2_5 : treeH 8 0 [1, 1, 2, 5] = true := by decide +kernel

private theorem branch_2_2_5 : treeH 9 1 [2, 2, 5] = true := by decide +kernel

private theorem branch_3_2_5 : treeH 9 0 [3, 2, 5] = true := by decide +kernel

private theorem base_3_5 : checkH [3, 5] = true := by decide +kernel

private theorem branch_1_3_5 : treeH 9 1 [1, 3, 5] = true := by decide +kernel

private theorem branch_2_3_5 : treeH 9 0 [2, 3, 5] = true := by decide +kernel

private theorem base_4_5 : checkH [4, 5] = true := by decide +kernel

private theorem branch_1_4_5 : treeH 9 0 [1, 4, 5] = true := by decide +kernel

private theorem branch_5_5 : treeH 10 0 [5, 5] = true := by decide +kernel

private theorem base_6 : checkH [6] = true := by decide +kernel

private theorem base_1_6 : checkH [1, 6] = true := by decide +kernel

private theorem base_1_1_6 : checkH [1, 1, 6] = true := by decide +kernel

private theorem branch_1_1_1_6 : treeH 8 0 [1, 1, 1, 6] = true := by decide +kernel

private theorem branch_2_1_6 : treeH 9 1 [2, 1, 6] = true := by decide +kernel

private theorem branch_3_1_6 : treeH 9 0 [3, 1, 6] = true := by decide +kernel

private theorem base_2_6 : checkH [2, 6] = true := by decide +kernel

private theorem branch_1_2_6 : treeH 9 1 [1, 2, 6] = true := by decide +kernel

private theorem branch_2_2_6 : treeH 9 0 [2, 2, 6] = true := by decide +kernel

private theorem base_3_6 : checkH [3, 6] = true := by decide +kernel

private theorem branch_1_3_6 : treeH 9 0 [1, 3, 6] = true := by decide +kernel

private theorem branch_4_6 : treeH 10 0 [4, 6] = true := by decide +kernel

private theorem base_7 : checkH [7] = true := by decide +kernel

private theorem base_1_7 : checkH [1, 7] = true := by decide +kernel

private theorem branch_1_1_7 : treeH 9 1 [1, 1, 7] = true := by decide +kernel

private theorem branch_2_1_7 : treeH 9 0 [2, 1, 7] = true := by decide +kernel

private theorem base_2_7 : checkH [2, 7] = true := by decide +kernel

private theorem branch_1_2_7 : treeH 9 0 [1, 2, 7] = true := by decide +kernel

private theorem branch_3_7 : treeH 10 0 [3, 7] = true := by decide +kernel

private theorem base_8 : checkH [8] = true := by decide +kernel

private theorem base_1_8 : checkH [1, 8] = true := by decide +kernel

private theorem branch_1_1_8 : treeH 9 0 [1, 1, 8] = true := by decide +kernel

private theorem branch_2_8 : treeH 10 0 [2, 8] = true := by decide +kernel

private theorem base_9 : checkH [9] = true := by decide +kernel

private theorem branch_1_9 : treeH 10 0 [1, 9] = true := by decide +kernel

private theorem branch_10 : treeH 11 1 [10] = true := by decide +kernel

private theorem branch_11 : treeH 11 0 [11] = true := by decide +kernel

private theorem branch_1_1_1_1_1_1 : treeH 6 2 [1, 1, 1, 1, 1, 1] = true := by
  apply check_split
  · exact base_1_1_1_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_1_1_1
  rfl

private theorem branch_2_1_1_1_1_1 : treeH 6 1 [2, 1, 1, 1, 1, 1] = true := by
  apply check_split
  · exact base_2_1_1_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_1_1_1
  rfl

private theorem branch_1_1_1_1_1 : treeH 7 4 [1, 1, 1, 1, 1] = true := by
  apply check_split
  · exact base_1_1_1_1_1
  apply all_split (n := 2)
  case b => exact branch_3_1_1_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_1_1
  rfl

private theorem branch_1_2_1_1_1_1 : treeH 6 1 [1, 2, 1, 1, 1, 1] = true := by
  apply check_split
  · exact base_1_2_1_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_1_1_1
  rfl

private theorem branch_2_1_1_1_1 : treeH 7 3 [2, 1, 1, 1, 1] = true := by
  apply check_split
  · exact base_2_1_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_2_1_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_1_1
  rfl

private theorem branch_3_1_1_1_1 : treeH 7 2 [3, 1, 1, 1, 1] = true := by
  apply check_split
  · exact base_3_1_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_3_1_1_1_1
  rfl

private theorem branch_1_1_1_1 : treeH 8 5 [1, 1, 1, 1] = true := by
  apply check_split
  · exact base_1_1_1_1
  apply all_split (n := 4)
  case b => exact branch_5_1_1_1_1
  apply all_split (n := 3)
  case b => exact branch_4_1_1_1_1
  apply all_split (n := 2)
  case b => exact branch_3_1_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_1
  rfl

private theorem branch_1_1_2_1_1_1 : treeH 6 1 [1, 1, 2, 1, 1, 1] = true := by
  apply check_split
  · exact base_1_1_2_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_1_1_1
  rfl

private theorem branch_1_2_1_1_1 : treeH 7 3 [1, 2, 1, 1, 1] = true := by
  apply check_split
  · exact base_1_2_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_2_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_1_1
  rfl

private theorem branch_2_2_1_1_1 : treeH 7 2 [2, 2, 1, 1, 1] = true := by
  apply check_split
  · exact base_2_2_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_2_1_1_1
  rfl

private theorem branch_2_1_1_1 : treeH 8 4 [2, 1, 1, 1] = true := by
  apply check_split
  · exact base_2_1_1_1
  apply all_split (n := 3)
  case b => exact branch_4_2_1_1_1
  apply all_split (n := 2)
  case b => exact branch_3_2_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_2_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_1
  rfl

private theorem branch_1_3_1_1_1 : treeH 7 2 [1, 3, 1, 1, 1] = true := by
  apply check_split
  · exact base_1_3_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_3_1_1_1
  rfl

private theorem branch_3_1_1_1 : treeH 8 3 [3, 1, 1, 1] = true := by
  apply check_split
  · exact base_3_1_1_1
  apply all_split (n := 2)
  case b => exact branch_3_3_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_3_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_3_1_1_1
  rfl

private theorem branch_4_1_1_1 : treeH 8 2 [4, 1, 1, 1] = true := by
  apply check_split
  · exact base_4_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_4_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_4_1_1_1
  rfl

private theorem branch_5_1_1_1 : treeH 8 1 [5, 1, 1, 1] = true := by
  apply check_split
  · exact base_5_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_5_1_1_1
  rfl

private theorem branch_1_1_1 : treeH 9 7 [1, 1, 1] = true := by
  apply check_split
  · exact base_1_1_1
  apply all_split (n := 5)
  case b => exact branch_6_1_1_1
  apply all_split (n := 4)
  case b => exact branch_5_1_1_1
  apply all_split (n := 3)
  case b => exact branch_4_1_1_1
  apply all_split (n := 2)
  case b => exact branch_3_1_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1
  rfl

private theorem branch_1_1_1_2_1_1 : treeH 6 1 [1, 1, 1, 2, 1, 1] = true := by
  apply check_split
  · exact base_1_1_1_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_2_1_1
  rfl

private theorem branch_1_1_2_1_1 : treeH 7 3 [1, 1, 2, 1, 1] = true := by
  apply check_split
  · exact base_1_1_2_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_1_1
  rfl

private theorem branch_2_1_2_1_1 : treeH 7 2 [2, 1, 2, 1, 1] = true := by
  apply check_split
  · exact base_2_1_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_2_1_1
  rfl

private theorem branch_1_2_1_1 : treeH 8 4 [1, 2, 1, 1] = true := by
  apply check_split
  · exact base_1_2_1_1
  apply all_split (n := 3)
  case b => exact branch_4_1_2_1_1
  apply all_split (n := 2)
  case b => exact branch_3_1_2_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_1
  rfl

private theorem branch_1_2_2_1_1 : treeH 7 2 [1, 2, 2, 1, 1] = true := by
  apply check_split
  · exact base_1_2_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_2_1_1
  rfl

private theorem branch_2_2_1_1 : treeH 8 3 [2, 2, 1, 1] = true := by
  apply check_split
  · exact base_2_2_1_1
  apply all_split (n := 2)
  case b => exact branch_3_2_2_1_1
  apply all_split (n := 1)
  case b => exact branch_2_2_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_2_1_1
  rfl

private theorem branch_3_2_1_1 : treeH 8 2 [3, 2, 1, 1] = true := by
  apply check_split
  · exact base_3_2_1_1
  apply all_split (n := 1)
  case b => exact branch_2_3_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_3_2_1_1
  rfl

private theorem branch_4_2_1_1 : treeH 8 1 [4, 2, 1, 1] = true := by
  apply check_split
  · exact base_4_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_4_2_1_1
  rfl

private theorem branch_2_1_1 : treeH 9 6 [2, 1, 1] = true := by
  apply check_split
  · exact base_2_1_1
  apply all_split (n := 4)
  case b => exact branch_5_2_1_1
  apply all_split (n := 3)
  case b => exact branch_4_2_1_1
  apply all_split (n := 2)
  case b => exact branch_3_2_1_1
  apply all_split (n := 1)
  case b => exact branch_2_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1
  rfl

private theorem branch_1_1_3_1_1 : treeH 7 2 [1, 1, 3, 1, 1] = true := by
  apply check_split
  · exact base_1_1_3_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_3_1_1
  rfl

private theorem branch_1_3_1_1 : treeH 8 3 [1, 3, 1, 1] = true := by
  apply check_split
  · exact base_1_3_1_1
  apply all_split (n := 2)
  case b => exact branch_3_1_3_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_3_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_3_1_1
  rfl

private theorem branch_2_3_1_1 : treeH 8 2 [2, 3, 1, 1] = true := by
  apply check_split
  · exact base_2_3_1_1
  apply all_split (n := 1)
  case b => exact branch_2_2_3_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_3_1_1
  rfl

private theorem branch_3_3_1_1 : treeH 8 1 [3, 3, 1, 1] = true := by
  apply check_split
  · exact base_3_3_1_1
  apply all_split (n := 0)
  case b => exact branch_1_3_3_1_1
  rfl

private theorem branch_3_1_1 : treeH 9 5 [3, 1, 1] = true := by
  apply check_split
  · exact base_3_1_1
  apply all_split (n := 3)
  case b => exact branch_4_3_1_1
  apply all_split (n := 2)
  case b => exact branch_3_3_1_1
  apply all_split (n := 1)
  case b => exact branch_2_3_1_1
  apply all_split (n := 0)
  case b => exact branch_1_3_1_1
  rfl

private theorem branch_1_4_1_1 : treeH 8 2 [1, 4, 1, 1] = true := by
  apply check_split
  · exact base_1_4_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_4_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_4_1_1
  rfl

private theorem branch_2_4_1_1 : treeH 8 1 [2, 4, 1, 1] = true := by
  apply check_split
  · exact base_2_4_1_1
  apply all_split (n := 0)
  case b => exact branch_1_2_4_1_1
  rfl

private theorem branch_4_1_1 : treeH 9 4 [4, 1, 1] = true := by
  apply check_split
  · exact base_4_1_1
  apply all_split (n := 2)
  case b => exact branch_3_4_1_1
  apply all_split (n := 1)
  case b => exact branch_2_4_1_1
  apply all_split (n := 0)
  case b => exact branch_1_4_1_1
  rfl

private theorem branch_1_5_1_1 : treeH 8 1 [1, 5, 1, 1] = true := by
  apply check_split
  · exact base_1_5_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_5_1_1
  rfl

private theorem branch_5_1_1 : treeH 9 3 [5, 1, 1] = true := by
  apply check_split
  · exact base_5_1_1
  apply all_split (n := 1)
  case b => exact branch_2_5_1_1
  apply all_split (n := 0)
  case b => exact branch_1_5_1_1
  rfl

private theorem branch_6_1_1 : treeH 9 2 [6, 1, 1] = true := by
  apply check_split
  · exact base_6_1_1
  apply all_split (n := 0)
  case b => exact branch_1_6_1_1
  rfl

private theorem branch_1_1 : treeH 10 8 [1, 1] = true := by
  apply check_split
  · exact base_1_1
  apply all_split (n := 7)
  case b => exact branch_8_1_1
  apply all_split (n := 6)
  case b => exact branch_7_1_1
  apply all_split (n := 5)
  case b => exact branch_6_1_1
  apply all_split (n := 4)
  case b => exact branch_5_1_1
  apply all_split (n := 3)
  case b => exact branch_4_1_1
  apply all_split (n := 2)
  case b => exact branch_3_1_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1
  rfl

private theorem branch_1_1_1_1_2_1 : treeH 6 1 [1, 1, 1, 1, 2, 1] = true := by
  apply check_split
  · exact base_1_1_1_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_1_2_1
  rfl

private theorem branch_1_1_1_2_1 : treeH 7 3 [1, 1, 1, 2, 1] = true := by
  apply check_split
  · exact base_1_1_1_2_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_2_1
  rfl

private theorem branch_2_1_1_2_1 : treeH 7 2 [2, 1, 1, 2, 1] = true := by
  apply check_split
  · exact base_2_1_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_2_1
  rfl

private theorem branch_1_1_2_1 : treeH 8 4 [1, 1, 2, 1] = true := by
  apply check_split
  · exact base_1_1_2_1
  apply all_split (n := 3)
  case b => exact branch_4_1_1_2_1
  apply all_split (n := 2)
  case b => exact branch_3_1_1_2_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_1
  rfl

private theorem branch_1_2_1_2_1 : treeH 7 2 [1, 2, 1, 2, 1] = true := by
  apply check_split
  · exact base_1_2_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_2_1
  rfl

private theorem branch_2_1_2_1 : treeH 8 3 [2, 1, 2, 1] = true := by
  apply check_split
  · exact base_2_1_2_1
  apply all_split (n := 2)
  case b => exact branch_3_2_1_2_1
  apply all_split (n := 1)
  case b => exact branch_2_2_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_2_1
  rfl

private theorem branch_3_1_2_1 : treeH 8 2 [3, 1, 2, 1] = true := by
  apply check_split
  · exact base_3_1_2_1
  apply all_split (n := 1)
  case b => exact branch_2_3_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_3_1_2_1
  rfl

private theorem branch_4_1_2_1 : treeH 8 1 [4, 1, 2, 1] = true := by
  apply check_split
  · exact base_4_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_4_1_2_1
  rfl

private theorem branch_1_2_1 : treeH 9 6 [1, 2, 1] = true := by
  apply check_split
  · exact base_1_2_1
  apply all_split (n := 4)
  case b => exact branch_5_1_2_1
  apply all_split (n := 3)
  case b => exact branch_4_1_2_1
  apply all_split (n := 2)
  case b => exact branch_3_1_2_1
  apply all_split (n := 1)
  case b => exact branch_2_1_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1
  rfl

private theorem branch_1_1_2_2_1 : treeH 7 2 [1, 1, 2, 2, 1] = true := by
  apply check_split
  · exact base_1_1_2_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_2_1
  rfl

private theorem branch_1_2_2_1 : treeH 8 3 [1, 2, 2, 1] = true := by
  apply check_split
  · exact base_1_2_2_1
  apply all_split (n := 2)
  case b => exact branch_3_1_2_2_1
  apply all_split (n := 1)
  case b => exact branch_2_1_2_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_2_1
  rfl

private theorem branch_2_2_2_1 : treeH 8 2 [2, 2, 2, 1] = true := by
  apply check_split
  · exact base_2_2_2_1
  apply all_split (n := 1)
  case b => exact branch_2_2_2_2_1
  apply all_split (n := 0)
  case b => exact branch_1_2_2_2_1
  rfl

private theorem branch_3_2_2_1 : treeH 8 1 [3, 2, 2, 1] = true := by
  apply check_split
  · exact base_3_2_2_1
  apply all_split (n := 0)
  case b => exact branch_1_3_2_2_1
  rfl

private theorem branch_2_2_1 : treeH 9 5 [2, 2, 1] = true := by
  apply check_split
  · exact base_2_2_1
  apply all_split (n := 3)
  case b => exact branch_4_2_2_1
  apply all_split (n := 2)
  case b => exact branch_3_2_2_1
  apply all_split (n := 1)
  case b => exact branch_2_2_2_1
  apply all_split (n := 0)
  case b => exact branch_1_2_2_1
  rfl

private theorem branch_1_3_2_1 : treeH 8 2 [1, 3, 2, 1] = true := by
  apply check_split
  · exact base_1_3_2_1
  apply all_split (n := 1)
  case b => exact branch_2_1_3_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_3_2_1
  rfl

private theorem branch_2_3_2_1 : treeH 8 1 [2, 3, 2, 1] = true := by
  apply check_split
  · exact base_2_3_2_1
  apply all_split (n := 0)
  case b => exact branch_1_2_3_2_1
  rfl

private theorem branch_3_2_1 : treeH 9 4 [3, 2, 1] = true := by
  apply check_split
  · exact base_3_2_1
  apply all_split (n := 2)
  case b => exact branch_3_3_2_1
  apply all_split (n := 1)
  case b => exact branch_2_3_2_1
  apply all_split (n := 0)
  case b => exact branch_1_3_2_1
  rfl

private theorem branch_1_4_2_1 : treeH 8 1 [1, 4, 2, 1] = true := by
  apply check_split
  · exact base_1_4_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1_4_2_1
  rfl

private theorem branch_4_2_1 : treeH 9 3 [4, 2, 1] = true := by
  apply check_split
  · exact base_4_2_1
  apply all_split (n := 1)
  case b => exact branch_2_4_2_1
  apply all_split (n := 0)
  case b => exact branch_1_4_2_1
  rfl

private theorem branch_5_2_1 : treeH 9 2 [5, 2, 1] = true := by
  apply check_split
  · exact base_5_2_1
  apply all_split (n := 0)
  case b => exact branch_1_5_2_1
  rfl

private theorem branch_2_1 : treeH 10 7 [2, 1] = true := by
  apply check_split
  · exact base_2_1
  apply all_split (n := 6)
  case b => exact branch_7_2_1
  apply all_split (n := 5)
  case b => exact branch_6_2_1
  apply all_split (n := 4)
  case b => exact branch_5_2_1
  apply all_split (n := 3)
  case b => exact branch_4_2_1
  apply all_split (n := 2)
  case b => exact branch_3_2_1
  apply all_split (n := 1)
  case b => exact branch_2_2_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1
  rfl

private theorem branch_1_1_1_3_1 : treeH 7 2 [1, 1, 1, 3, 1] = true := by
  apply check_split
  · exact base_1_1_1_3_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_3_1
  rfl

private theorem branch_1_1_3_1 : treeH 8 3 [1, 1, 3, 1] = true := by
  apply check_split
  · exact base_1_1_3_1
  apply all_split (n := 2)
  case b => exact branch_3_1_1_3_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_3_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_3_1
  rfl

private theorem branch_2_1_3_1 : treeH 8 2 [2, 1, 3, 1] = true := by
  apply check_split
  · exact base_2_1_3_1
  apply all_split (n := 1)
  case b => exact branch_2_2_1_3_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_3_1
  rfl

private theorem branch_3_1_3_1 : treeH 8 1 [3, 1, 3, 1] = true := by
  apply check_split
  · exact base_3_1_3_1
  apply all_split (n := 0)
  case b => exact branch_1_3_1_3_1
  rfl

private theorem branch_1_3_1 : treeH 9 5 [1, 3, 1] = true := by
  apply check_split
  · exact base_1_3_1
  apply all_split (n := 3)
  case b => exact branch_4_1_3_1
  apply all_split (n := 2)
  case b => exact branch_3_1_3_1
  apply all_split (n := 1)
  case b => exact branch_2_1_3_1
  apply all_split (n := 0)
  case b => exact branch_1_1_3_1
  rfl

private theorem branch_1_2_3_1 : treeH 8 2 [1, 2, 3, 1] = true := by
  apply check_split
  · exact base_1_2_3_1
  apply all_split (n := 1)
  case b => exact branch_2_1_2_3_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_3_1
  rfl

private theorem branch_2_2_3_1 : treeH 8 1 [2, 2, 3, 1] = true := by
  apply check_split
  · exact base_2_2_3_1
  apply all_split (n := 0)
  case b => exact branch_1_2_2_3_1
  rfl

private theorem branch_2_3_1 : treeH 9 4 [2, 3, 1] = true := by
  apply check_split
  · exact base_2_3_1
  apply all_split (n := 2)
  case b => exact branch_3_2_3_1
  apply all_split (n := 1)
  case b => exact branch_2_2_3_1
  apply all_split (n := 0)
  case b => exact branch_1_2_3_1
  rfl

private theorem branch_1_3_3_1 : treeH 8 1 [1, 3, 3, 1] = true := by
  apply check_split
  · exact base_1_3_3_1
  apply all_split (n := 0)
  case b => exact branch_1_1_3_3_1
  rfl

private theorem branch_3_3_1 : treeH 9 3 [3, 3, 1] = true := by
  apply check_split
  · exact base_3_3_1
  apply all_split (n := 1)
  case b => exact branch_2_3_3_1
  apply all_split (n := 0)
  case b => exact branch_1_3_3_1
  rfl

private theorem branch_4_3_1 : treeH 9 2 [4, 3, 1] = true := by
  apply check_split
  · exact base_4_3_1
  apply all_split (n := 0)
  case b => exact branch_1_4_3_1
  rfl

private theorem branch_3_1 : treeH 10 6 [3, 1] = true := by
  apply check_split
  · exact base_3_1
  apply all_split (n := 5)
  case b => exact branch_6_3_1
  apply all_split (n := 4)
  case b => exact branch_5_3_1
  apply all_split (n := 3)
  case b => exact branch_4_3_1
  apply all_split (n := 2)
  case b => exact branch_3_3_1
  apply all_split (n := 1)
  case b => exact branch_2_3_1
  apply all_split (n := 0)
  case b => exact branch_1_3_1
  rfl

private theorem branch_1_1_4_1 : treeH 8 2 [1, 1, 4, 1] = true := by
  apply check_split
  · exact base_1_1_4_1
  apply all_split (n := 1)
  case b => exact branch_2_1_1_4_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_4_1
  rfl

private theorem branch_2_1_4_1 : treeH 8 1 [2, 1, 4, 1] = true := by
  apply check_split
  · exact base_2_1_4_1
  apply all_split (n := 0)
  case b => exact branch_1_2_1_4_1
  rfl

private theorem branch_1_4_1 : treeH 9 4 [1, 4, 1] = true := by
  apply check_split
  · exact base_1_4_1
  apply all_split (n := 2)
  case b => exact branch_3_1_4_1
  apply all_split (n := 1)
  case b => exact branch_2_1_4_1
  apply all_split (n := 0)
  case b => exact branch_1_1_4_1
  rfl

private theorem branch_1_2_4_1 : treeH 8 1 [1, 2, 4, 1] = true := by
  apply check_split
  · exact base_1_2_4_1
  apply all_split (n := 0)
  case b => exact branch_1_1_2_4_1
  rfl

private theorem branch_2_4_1 : treeH 9 3 [2, 4, 1] = true := by
  apply check_split
  · exact base_2_4_1
  apply all_split (n := 1)
  case b => exact branch_2_2_4_1
  apply all_split (n := 0)
  case b => exact branch_1_2_4_1
  rfl

private theorem branch_3_4_1 : treeH 9 2 [3, 4, 1] = true := by
  apply check_split
  · exact base_3_4_1
  apply all_split (n := 0)
  case b => exact branch_1_3_4_1
  rfl

private theorem branch_4_1 : treeH 10 5 [4, 1] = true := by
  apply check_split
  · exact base_4_1
  apply all_split (n := 4)
  case b => exact branch_5_4_1
  apply all_split (n := 3)
  case b => exact branch_4_4_1
  apply all_split (n := 2)
  case b => exact branch_3_4_1
  apply all_split (n := 1)
  case b => exact branch_2_4_1
  apply all_split (n := 0)
  case b => exact branch_1_4_1
  rfl

private theorem branch_1_1_5_1 : treeH 8 1 [1, 1, 5, 1] = true := by
  apply check_split
  · exact base_1_1_5_1
  apply all_split (n := 0)
  case b => exact branch_1_1_1_5_1
  rfl

private theorem branch_1_5_1 : treeH 9 3 [1, 5, 1] = true := by
  apply check_split
  · exact base_1_5_1
  apply all_split (n := 1)
  case b => exact branch_2_1_5_1
  apply all_split (n := 0)
  case b => exact branch_1_1_5_1
  rfl

private theorem branch_2_5_1 : treeH 9 2 [2, 5, 1] = true := by
  apply check_split
  · exact base_2_5_1
  apply all_split (n := 0)
  case b => exact branch_1_2_5_1
  rfl

private theorem branch_5_1 : treeH 10 4 [5, 1] = true := by
  apply check_split
  · exact base_5_1
  apply all_split (n := 3)
  case b => exact branch_4_5_1
  apply all_split (n := 2)
  case b => exact branch_3_5_1
  apply all_split (n := 1)
  case b => exact branch_2_5_1
  apply all_split (n := 0)
  case b => exact branch_1_5_1
  rfl

private theorem branch_1_6_1 : treeH 9 2 [1, 6, 1] = true := by
  apply check_split
  · exact base_1_6_1
  apply all_split (n := 0)
  case b => exact branch_1_1_6_1
  rfl

private theorem branch_6_1 : treeH 10 3 [6, 1] = true := by
  apply check_split
  · exact base_6_1
  apply all_split (n := 2)
  case b => exact branch_3_6_1
  apply all_split (n := 1)
  case b => exact branch_2_6_1
  apply all_split (n := 0)
  case b => exact branch_1_6_1
  rfl

private theorem branch_7_1 : treeH 10 2 [7, 1] = true := by
  apply check_split
  · exact base_7_1
  apply all_split (n := 1)
  case b => exact branch_2_7_1
  apply all_split (n := 0)
  case b => exact branch_1_7_1
  rfl

private theorem branch_8_1 : treeH 10 1 [8, 1] = true := by
  apply check_split
  · exact base_8_1
  apply all_split (n := 0)
  case b => exact branch_1_8_1
  rfl

private theorem branch_1 : treeH 11 10 [1] = true := by
  apply check_split
  · exact base_1
  apply all_split (n := 8)
  case b => exact branch_9_1
  apply all_split (n := 7)
  case b => exact branch_8_1
  apply all_split (n := 6)
  case b => exact branch_7_1
  apply all_split (n := 5)
  case b => exact branch_6_1
  apply all_split (n := 4)
  case b => exact branch_5_1
  apply all_split (n := 3)
  case b => exact branch_4_1
  apply all_split (n := 2)
  case b => exact branch_3_1
  apply all_split (n := 1)
  case b => exact branch_2_1
  apply all_split (n := 0)
  case b => exact branch_1_1
  rfl

private theorem branch_1_1_1_1_1_2 : treeH 6 1 [1, 1, 1, 1, 1, 2] = true := by
  apply check_split
  · exact base_1_1_1_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_1_1_2
  rfl

private theorem branch_1_1_1_1_2 : treeH 7 3 [1, 1, 1, 1, 2] = true := by
  apply check_split
  · exact base_1_1_1_1_2
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_1_2
  rfl

private theorem branch_2_1_1_1_2 : treeH 7 2 [2, 1, 1, 1, 2] = true := by
  apply check_split
  · exact base_2_1_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_1_2
  rfl

private theorem branch_1_1_1_2 : treeH 8 4 [1, 1, 1, 2] = true := by
  apply check_split
  · exact base_1_1_1_2
  apply all_split (n := 3)
  case b => exact branch_4_1_1_1_2
  apply all_split (n := 2)
  case b => exact branch_3_1_1_1_2
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_2
  rfl

private theorem branch_1_2_1_1_2 : treeH 7 2 [1, 2, 1, 1, 2] = true := by
  apply check_split
  · exact base_1_2_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_1_2
  rfl

private theorem branch_2_1_1_2 : treeH 8 3 [2, 1, 1, 2] = true := by
  apply check_split
  · exact base_2_1_1_2
  apply all_split (n := 2)
  case b => exact branch_3_2_1_1_2
  apply all_split (n := 1)
  case b => exact branch_2_2_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_2
  rfl

private theorem branch_3_1_1_2 : treeH 8 2 [3, 1, 1, 2] = true := by
  apply check_split
  · exact base_3_1_1_2
  apply all_split (n := 1)
  case b => exact branch_2_3_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_3_1_1_2
  rfl

private theorem branch_4_1_1_2 : treeH 8 1 [4, 1, 1, 2] = true := by
  apply check_split
  · exact base_4_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_4_1_1_2
  rfl

private theorem branch_1_1_2 : treeH 9 6 [1, 1, 2] = true := by
  apply check_split
  · exact base_1_1_2
  apply all_split (n := 4)
  case b => exact branch_5_1_1_2
  apply all_split (n := 3)
  case b => exact branch_4_1_1_2
  apply all_split (n := 2)
  case b => exact branch_3_1_1_2
  apply all_split (n := 1)
  case b => exact branch_2_1_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2
  rfl

private theorem branch_1_1_2_1_2 : treeH 7 2 [1, 1, 2, 1, 2] = true := by
  apply check_split
  · exact base_1_1_2_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_1_2
  rfl

private theorem branch_1_2_1_2 : treeH 8 3 [1, 2, 1, 2] = true := by
  apply check_split
  · exact base_1_2_1_2
  apply all_split (n := 2)
  case b => exact branch_3_1_2_1_2
  apply all_split (n := 1)
  case b => exact branch_2_1_2_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_2
  rfl

private theorem branch_2_2_1_2 : treeH 8 2 [2, 2, 1, 2] = true := by
  apply check_split
  · exact base_2_2_1_2
  apply all_split (n := 1)
  case b => exact branch_2_2_2_1_2
  apply all_split (n := 0)
  case b => exact branch_1_2_2_1_2
  rfl

private theorem branch_3_2_1_2 : treeH 8 1 [3, 2, 1, 2] = true := by
  apply check_split
  · exact base_3_2_1_2
  apply all_split (n := 0)
  case b => exact branch_1_3_2_1_2
  rfl

private theorem branch_2_1_2 : treeH 9 5 [2, 1, 2] = true := by
  apply check_split
  · exact base_2_1_2
  apply all_split (n := 3)
  case b => exact branch_4_2_1_2
  apply all_split (n := 2)
  case b => exact branch_3_2_1_2
  apply all_split (n := 1)
  case b => exact branch_2_2_1_2
  apply all_split (n := 0)
  case b => exact branch_1_2_1_2
  rfl

private theorem branch_1_3_1_2 : treeH 8 2 [1, 3, 1, 2] = true := by
  apply check_split
  · exact base_1_3_1_2
  apply all_split (n := 1)
  case b => exact branch_2_1_3_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_3_1_2
  rfl

private theorem branch_2_3_1_2 : treeH 8 1 [2, 3, 1, 2] = true := by
  apply check_split
  · exact base_2_3_1_2
  apply all_split (n := 0)
  case b => exact branch_1_2_3_1_2
  rfl

private theorem branch_3_1_2 : treeH 9 4 [3, 1, 2] = true := by
  apply check_split
  · exact base_3_1_2
  apply all_split (n := 2)
  case b => exact branch_3_3_1_2
  apply all_split (n := 1)
  case b => exact branch_2_3_1_2
  apply all_split (n := 0)
  case b => exact branch_1_3_1_2
  rfl

private theorem branch_1_4_1_2 : treeH 8 1 [1, 4, 1, 2] = true := by
  apply check_split
  · exact base_1_4_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_4_1_2
  rfl

private theorem branch_4_1_2 : treeH 9 3 [4, 1, 2] = true := by
  apply check_split
  · exact base_4_1_2
  apply all_split (n := 1)
  case b => exact branch_2_4_1_2
  apply all_split (n := 0)
  case b => exact branch_1_4_1_2
  rfl

private theorem branch_5_1_2 : treeH 9 2 [5, 1, 2] = true := by
  apply check_split
  · exact base_5_1_2
  apply all_split (n := 0)
  case b => exact branch_1_5_1_2
  rfl

private theorem branch_1_2 : treeH 10 7 [1, 2] = true := by
  apply check_split
  · exact base_1_2
  apply all_split (n := 6)
  case b => exact branch_7_1_2
  apply all_split (n := 5)
  case b => exact branch_6_1_2
  apply all_split (n := 4)
  case b => exact branch_5_1_2
  apply all_split (n := 3)
  case b => exact branch_4_1_2
  apply all_split (n := 2)
  case b => exact branch_3_1_2
  apply all_split (n := 1)
  case b => exact branch_2_1_2
  apply all_split (n := 0)
  case b => exact branch_1_1_2
  rfl

private theorem branch_1_1_1_2_2 : treeH 7 2 [1, 1, 1, 2, 2] = true := by
  apply check_split
  · exact base_1_1_1_2_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_2_2
  rfl

private theorem branch_1_1_2_2 : treeH 8 3 [1, 1, 2, 2] = true := by
  apply check_split
  · exact base_1_1_2_2
  apply all_split (n := 2)
  case b => exact branch_3_1_1_2_2
  apply all_split (n := 1)
  case b => exact branch_2_1_1_2_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_2
  rfl

private theorem branch_2_1_2_2 : treeH 8 2 [2, 1, 2, 2] = true := by
  apply check_split
  · exact base_2_1_2_2
  apply all_split (n := 1)
  case b => exact branch_2_2_1_2_2
  apply all_split (n := 0)
  case b => exact branch_1_2_1_2_2
  rfl

private theorem branch_3_1_2_2 : treeH 8 1 [3, 1, 2, 2] = true := by
  apply check_split
  · exact base_3_1_2_2
  apply all_split (n := 0)
  case b => exact branch_1_3_1_2_2
  rfl

private theorem branch_1_2_2 : treeH 9 5 [1, 2, 2] = true := by
  apply check_split
  · exact base_1_2_2
  apply all_split (n := 3)
  case b => exact branch_4_1_2_2
  apply all_split (n := 2)
  case b => exact branch_3_1_2_2
  apply all_split (n := 1)
  case b => exact branch_2_1_2_2
  apply all_split (n := 0)
  case b => exact branch_1_1_2_2
  rfl

private theorem branch_1_2_2_2 : treeH 8 2 [1, 2, 2, 2] = true := by
  apply check_split
  · exact base_1_2_2_2
  apply all_split (n := 1)
  case b => exact branch_2_1_2_2_2
  apply all_split (n := 0)
  case b => exact branch_1_1_2_2_2
  rfl

private theorem branch_2_2_2_2 : treeH 8 1 [2, 2, 2, 2] = true := by
  apply check_split
  · exact base_2_2_2_2
  apply all_split (n := 0)
  case b => exact branch_1_2_2_2_2
  rfl

private theorem branch_2_2_2 : treeH 9 4 [2, 2, 2] = true := by
  apply check_split
  · exact base_2_2_2
  apply all_split (n := 2)
  case b => exact branch_3_2_2_2
  apply all_split (n := 1)
  case b => exact branch_2_2_2_2
  apply all_split (n := 0)
  case b => exact branch_1_2_2_2
  rfl

private theorem branch_1_3_2_2 : treeH 8 1 [1, 3, 2, 2] = true := by
  apply check_split
  · exact base_1_3_2_2
  apply all_split (n := 0)
  case b => exact branch_1_1_3_2_2
  rfl

private theorem branch_3_2_2 : treeH 9 3 [3, 2, 2] = true := by
  apply check_split
  · exact base_3_2_2
  apply all_split (n := 1)
  case b => exact branch_2_3_2_2
  apply all_split (n := 0)
  case b => exact branch_1_3_2_2
  rfl

private theorem branch_4_2_2 : treeH 9 2 [4, 2, 2] = true := by
  apply check_split
  · exact base_4_2_2
  apply all_split (n := 0)
  case b => exact branch_1_4_2_2
  rfl

private theorem branch_2_2 : treeH 10 6 [2, 2] = true := by
  apply check_split
  · exact base_2_2
  apply all_split (n := 5)
  case b => exact branch_6_2_2
  apply all_split (n := 4)
  case b => exact branch_5_2_2
  apply all_split (n := 3)
  case b => exact branch_4_2_2
  apply all_split (n := 2)
  case b => exact branch_3_2_2
  apply all_split (n := 1)
  case b => exact branch_2_2_2
  apply all_split (n := 0)
  case b => exact branch_1_2_2
  rfl

private theorem branch_1_1_3_2 : treeH 8 2 [1, 1, 3, 2] = true := by
  apply check_split
  · exact base_1_1_3_2
  apply all_split (n := 1)
  case b => exact branch_2_1_1_3_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_3_2
  rfl

private theorem branch_2_1_3_2 : treeH 8 1 [2, 1, 3, 2] = true := by
  apply check_split
  · exact base_2_1_3_2
  apply all_split (n := 0)
  case b => exact branch_1_2_1_3_2
  rfl

private theorem branch_1_3_2 : treeH 9 4 [1, 3, 2] = true := by
  apply check_split
  · exact base_1_3_2
  apply all_split (n := 2)
  case b => exact branch_3_1_3_2
  apply all_split (n := 1)
  case b => exact branch_2_1_3_2
  apply all_split (n := 0)
  case b => exact branch_1_1_3_2
  rfl

private theorem branch_1_2_3_2 : treeH 8 1 [1, 2, 3, 2] = true := by
  apply check_split
  · exact base_1_2_3_2
  apply all_split (n := 0)
  case b => exact branch_1_1_2_3_2
  rfl

private theorem branch_2_3_2 : treeH 9 3 [2, 3, 2] = true := by
  apply check_split
  · exact base_2_3_2
  apply all_split (n := 1)
  case b => exact branch_2_2_3_2
  apply all_split (n := 0)
  case b => exact branch_1_2_3_2
  rfl

private theorem branch_3_3_2 : treeH 9 2 [3, 3, 2] = true := by
  apply check_split
  · exact base_3_3_2
  apply all_split (n := 0)
  case b => exact branch_1_3_3_2
  rfl

private theorem branch_3_2 : treeH 10 5 [3, 2] = true := by
  apply check_split
  · exact base_3_2
  apply all_split (n := 4)
  case b => exact branch_5_3_2
  apply all_split (n := 3)
  case b => exact branch_4_3_2
  apply all_split (n := 2)
  case b => exact branch_3_3_2
  apply all_split (n := 1)
  case b => exact branch_2_3_2
  apply all_split (n := 0)
  case b => exact branch_1_3_2
  rfl

private theorem branch_1_1_4_2 : treeH 8 1 [1, 1, 4, 2] = true := by
  apply check_split
  · exact base_1_1_4_2
  apply all_split (n := 0)
  case b => exact branch_1_1_1_4_2
  rfl

private theorem branch_1_4_2 : treeH 9 3 [1, 4, 2] = true := by
  apply check_split
  · exact base_1_4_2
  apply all_split (n := 1)
  case b => exact branch_2_1_4_2
  apply all_split (n := 0)
  case b => exact branch_1_1_4_2
  rfl

private theorem branch_2_4_2 : treeH 9 2 [2, 4, 2] = true := by
  apply check_split
  · exact base_2_4_2
  apply all_split (n := 0)
  case b => exact branch_1_2_4_2
  rfl

private theorem branch_4_2 : treeH 10 4 [4, 2] = true := by
  apply check_split
  · exact base_4_2
  apply all_split (n := 3)
  case b => exact branch_4_4_2
  apply all_split (n := 2)
  case b => exact branch_3_4_2
  apply all_split (n := 1)
  case b => exact branch_2_4_2
  apply all_split (n := 0)
  case b => exact branch_1_4_2
  rfl

private theorem branch_1_5_2 : treeH 9 2 [1, 5, 2] = true := by
  apply check_split
  · exact base_1_5_2
  apply all_split (n := 0)
  case b => exact branch_1_1_5_2
  rfl

private theorem branch_5_2 : treeH 10 3 [5, 2] = true := by
  apply check_split
  · exact base_5_2
  apply all_split (n := 2)
  case b => exact branch_3_5_2
  apply all_split (n := 1)
  case b => exact branch_2_5_2
  apply all_split (n := 0)
  case b => exact branch_1_5_2
  rfl

private theorem branch_6_2 : treeH 10 2 [6, 2] = true := by
  apply check_split
  · exact base_6_2
  apply all_split (n := 1)
  case b => exact branch_2_6_2
  apply all_split (n := 0)
  case b => exact branch_1_6_2
  rfl

private theorem branch_7_2 : treeH 10 1 [7, 2] = true := by
  apply check_split
  · exact base_7_2
  apply all_split (n := 0)
  case b => exact branch_1_7_2
  rfl

private theorem branch_2 : treeH 11 9 [2] = true := by
  apply check_split
  · exact base_2
  apply all_split (n := 7)
  case b => exact branch_8_2
  apply all_split (n := 6)
  case b => exact branch_7_2
  apply all_split (n := 5)
  case b => exact branch_6_2
  apply all_split (n := 4)
  case b => exact branch_5_2
  apply all_split (n := 3)
  case b => exact branch_4_2
  apply all_split (n := 2)
  case b => exact branch_3_2
  apply all_split (n := 1)
  case b => exact branch_2_2
  apply all_split (n := 0)
  case b => exact branch_1_2
  rfl

private theorem branch_1_1_1_1_3 : treeH 7 2 [1, 1, 1, 1, 3] = true := by
  apply check_split
  · exact base_1_1_1_1_3
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_1_3
  rfl

private theorem branch_1_1_1_3 : treeH 8 3 [1, 1, 1, 3] = true := by
  apply check_split
  · exact base_1_1_1_3
  apply all_split (n := 2)
  case b => exact branch_3_1_1_1_3
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_3
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_3
  rfl

private theorem branch_2_1_1_3 : treeH 8 2 [2, 1, 1, 3] = true := by
  apply check_split
  · exact base_2_1_1_3
  apply all_split (n := 1)
  case b => exact branch_2_2_1_1_3
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_3
  rfl

private theorem branch_3_1_1_3 : treeH 8 1 [3, 1, 1, 3] = true := by
  apply check_split
  · exact base_3_1_1_3
  apply all_split (n := 0)
  case b => exact branch_1_3_1_1_3
  rfl

private theorem branch_1_1_3 : treeH 9 5 [1, 1, 3] = true := by
  apply check_split
  · exact base_1_1_3
  apply all_split (n := 3)
  case b => exact branch_4_1_1_3
  apply all_split (n := 2)
  case b => exact branch_3_1_1_3
  apply all_split (n := 1)
  case b => exact branch_2_1_1_3
  apply all_split (n := 0)
  case b => exact branch_1_1_1_3
  rfl

private theorem branch_1_2_1_3 : treeH 8 2 [1, 2, 1, 3] = true := by
  apply check_split
  · exact base_1_2_1_3
  apply all_split (n := 1)
  case b => exact branch_2_1_2_1_3
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_3
  rfl

private theorem branch_2_2_1_3 : treeH 8 1 [2, 2, 1, 3] = true := by
  apply check_split
  · exact base_2_2_1_3
  apply all_split (n := 0)
  case b => exact branch_1_2_2_1_3
  rfl

private theorem branch_2_1_3 : treeH 9 4 [2, 1, 3] = true := by
  apply check_split
  · exact base_2_1_3
  apply all_split (n := 2)
  case b => exact branch_3_2_1_3
  apply all_split (n := 1)
  case b => exact branch_2_2_1_3
  apply all_split (n := 0)
  case b => exact branch_1_2_1_3
  rfl

private theorem branch_1_3_1_3 : treeH 8 1 [1, 3, 1, 3] = true := by
  apply check_split
  · exact base_1_3_1_3
  apply all_split (n := 0)
  case b => exact branch_1_1_3_1_3
  rfl

private theorem branch_3_1_3 : treeH 9 3 [3, 1, 3] = true := by
  apply check_split
  · exact base_3_1_3
  apply all_split (n := 1)
  case b => exact branch_2_3_1_3
  apply all_split (n := 0)
  case b => exact branch_1_3_1_3
  rfl

private theorem branch_4_1_3 : treeH 9 2 [4, 1, 3] = true := by
  apply check_split
  · exact base_4_1_3
  apply all_split (n := 0)
  case b => exact branch_1_4_1_3
  rfl

private theorem branch_1_3 : treeH 10 6 [1, 3] = true := by
  apply check_split
  · exact base_1_3
  apply all_split (n := 5)
  case b => exact branch_6_1_3
  apply all_split (n := 4)
  case b => exact branch_5_1_3
  apply all_split (n := 3)
  case b => exact branch_4_1_3
  apply all_split (n := 2)
  case b => exact branch_3_1_3
  apply all_split (n := 1)
  case b => exact branch_2_1_3
  apply all_split (n := 0)
  case b => exact branch_1_1_3
  rfl

private theorem branch_1_1_2_3 : treeH 8 2 [1, 1, 2, 3] = true := by
  apply check_split
  · exact base_1_1_2_3
  apply all_split (n := 1)
  case b => exact branch_2_1_1_2_3
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_3
  rfl

private theorem branch_2_1_2_3 : treeH 8 1 [2, 1, 2, 3] = true := by
  apply check_split
  · exact base_2_1_2_3
  apply all_split (n := 0)
  case b => exact branch_1_2_1_2_3
  rfl

private theorem branch_1_2_3 : treeH 9 4 [1, 2, 3] = true := by
  apply check_split
  · exact base_1_2_3
  apply all_split (n := 2)
  case b => exact branch_3_1_2_3
  apply all_split (n := 1)
  case b => exact branch_2_1_2_3
  apply all_split (n := 0)
  case b => exact branch_1_1_2_3
  rfl

private theorem branch_1_2_2_3 : treeH 8 1 [1, 2, 2, 3] = true := by
  apply check_split
  · exact base_1_2_2_3
  apply all_split (n := 0)
  case b => exact branch_1_1_2_2_3
  rfl

private theorem branch_2_2_3 : treeH 9 3 [2, 2, 3] = true := by
  apply check_split
  · exact base_2_2_3
  apply all_split (n := 1)
  case b => exact branch_2_2_2_3
  apply all_split (n := 0)
  case b => exact branch_1_2_2_3
  rfl

private theorem branch_3_2_3 : treeH 9 2 [3, 2, 3] = true := by
  apply check_split
  · exact base_3_2_3
  apply all_split (n := 0)
  case b => exact branch_1_3_2_3
  rfl

private theorem branch_2_3 : treeH 10 5 [2, 3] = true := by
  apply check_split
  · exact base_2_3
  apply all_split (n := 4)
  case b => exact branch_5_2_3
  apply all_split (n := 3)
  case b => exact branch_4_2_3
  apply all_split (n := 2)
  case b => exact branch_3_2_3
  apply all_split (n := 1)
  case b => exact branch_2_2_3
  apply all_split (n := 0)
  case b => exact branch_1_2_3
  rfl

private theorem branch_1_1_3_3 : treeH 8 1 [1, 1, 3, 3] = true := by
  apply check_split
  · exact base_1_1_3_3
  apply all_split (n := 0)
  case b => exact branch_1_1_1_3_3
  rfl

private theorem branch_1_3_3 : treeH 9 3 [1, 3, 3] = true := by
  apply check_split
  · exact base_1_3_3
  apply all_split (n := 1)
  case b => exact branch_2_1_3_3
  apply all_split (n := 0)
  case b => exact branch_1_1_3_3
  rfl

private theorem branch_2_3_3 : treeH 9 2 [2, 3, 3] = true := by
  apply check_split
  · exact base_2_3_3
  apply all_split (n := 0)
  case b => exact branch_1_2_3_3
  rfl

private theorem branch_3_3 : treeH 10 4 [3, 3] = true := by
  apply check_split
  · exact base_3_3
  apply all_split (n := 3)
  case b => exact branch_4_3_3
  apply all_split (n := 2)
  case b => exact branch_3_3_3
  apply all_split (n := 1)
  case b => exact branch_2_3_3
  apply all_split (n := 0)
  case b => exact branch_1_3_3
  rfl

private theorem branch_1_4_3 : treeH 9 2 [1, 4, 3] = true := by
  apply check_split
  · exact base_1_4_3
  apply all_split (n := 0)
  case b => exact branch_1_1_4_3
  rfl

private theorem branch_4_3 : treeH 10 3 [4, 3] = true := by
  apply check_split
  · exact base_4_3
  apply all_split (n := 2)
  case b => exact branch_3_4_3
  apply all_split (n := 1)
  case b => exact branch_2_4_3
  apply all_split (n := 0)
  case b => exact branch_1_4_3
  rfl

private theorem branch_5_3 : treeH 10 2 [5, 3] = true := by
  apply check_split
  · exact base_5_3
  apply all_split (n := 1)
  case b => exact branch_2_5_3
  apply all_split (n := 0)
  case b => exact branch_1_5_3
  rfl

private theorem branch_6_3 : treeH 10 1 [6, 3] = true := by
  apply check_split
  · exact base_6_3
  apply all_split (n := 0)
  case b => exact branch_1_6_3
  rfl

private theorem branch_3 : treeH 11 8 [3] = true := by
  apply check_split
  · exact base_3
  apply all_split (n := 6)
  case b => exact branch_7_3
  apply all_split (n := 5)
  case b => exact branch_6_3
  apply all_split (n := 4)
  case b => exact branch_5_3
  apply all_split (n := 3)
  case b => exact branch_4_3
  apply all_split (n := 2)
  case b => exact branch_3_3
  apply all_split (n := 1)
  case b => exact branch_2_3
  apply all_split (n := 0)
  case b => exact branch_1_3
  rfl

private theorem branch_1_1_1_4 : treeH 8 2 [1, 1, 1, 4] = true := by
  apply check_split
  · exact base_1_1_1_4
  apply all_split (n := 1)
  case b => exact branch_2_1_1_1_4
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_4
  rfl

private theorem branch_2_1_1_4 : treeH 8 1 [2, 1, 1, 4] = true := by
  apply check_split
  · exact base_2_1_1_4
  apply all_split (n := 0)
  case b => exact branch_1_2_1_1_4
  rfl

private theorem branch_1_1_4 : treeH 9 4 [1, 1, 4] = true := by
  apply check_split
  · exact base_1_1_4
  apply all_split (n := 2)
  case b => exact branch_3_1_1_4
  apply all_split (n := 1)
  case b => exact branch_2_1_1_4
  apply all_split (n := 0)
  case b => exact branch_1_1_1_4
  rfl

private theorem branch_1_2_1_4 : treeH 8 1 [1, 2, 1, 4] = true := by
  apply check_split
  · exact base_1_2_1_4
  apply all_split (n := 0)
  case b => exact branch_1_1_2_1_4
  rfl

private theorem branch_2_1_4 : treeH 9 3 [2, 1, 4] = true := by
  apply check_split
  · exact base_2_1_4
  apply all_split (n := 1)
  case b => exact branch_2_2_1_4
  apply all_split (n := 0)
  case b => exact branch_1_2_1_4
  rfl

private theorem branch_3_1_4 : treeH 9 2 [3, 1, 4] = true := by
  apply check_split
  · exact base_3_1_4
  apply all_split (n := 0)
  case b => exact branch_1_3_1_4
  rfl

private theorem branch_1_4 : treeH 10 5 [1, 4] = true := by
  apply check_split
  · exact base_1_4
  apply all_split (n := 4)
  case b => exact branch_5_1_4
  apply all_split (n := 3)
  case b => exact branch_4_1_4
  apply all_split (n := 2)
  case b => exact branch_3_1_4
  apply all_split (n := 1)
  case b => exact branch_2_1_4
  apply all_split (n := 0)
  case b => exact branch_1_1_4
  rfl

private theorem branch_1_1_2_4 : treeH 8 1 [1, 1, 2, 4] = true := by
  apply check_split
  · exact base_1_1_2_4
  apply all_split (n := 0)
  case b => exact branch_1_1_1_2_4
  rfl

private theorem branch_1_2_4 : treeH 9 3 [1, 2, 4] = true := by
  apply check_split
  · exact base_1_2_4
  apply all_split (n := 1)
  case b => exact branch_2_1_2_4
  apply all_split (n := 0)
  case b => exact branch_1_1_2_4
  rfl

private theorem branch_2_2_4 : treeH 9 2 [2, 2, 4] = true := by
  apply check_split
  · exact base_2_2_4
  apply all_split (n := 0)
  case b => exact branch_1_2_2_4
  rfl

private theorem branch_2_4 : treeH 10 4 [2, 4] = true := by
  apply check_split
  · exact base_2_4
  apply all_split (n := 3)
  case b => exact branch_4_2_4
  apply all_split (n := 2)
  case b => exact branch_3_2_4
  apply all_split (n := 1)
  case b => exact branch_2_2_4
  apply all_split (n := 0)
  case b => exact branch_1_2_4
  rfl

private theorem branch_1_3_4 : treeH 9 2 [1, 3, 4] = true := by
  apply check_split
  · exact base_1_3_4
  apply all_split (n := 0)
  case b => exact branch_1_1_3_4
  rfl

private theorem branch_3_4 : treeH 10 3 [3, 4] = true := by
  apply check_split
  · exact base_3_4
  apply all_split (n := 2)
  case b => exact branch_3_3_4
  apply all_split (n := 1)
  case b => exact branch_2_3_4
  apply all_split (n := 0)
  case b => exact branch_1_3_4
  rfl

private theorem branch_4_4 : treeH 10 2 [4, 4] = true := by
  apply check_split
  · exact base_4_4
  apply all_split (n := 1)
  case b => exact branch_2_4_4
  apply all_split (n := 0)
  case b => exact branch_1_4_4
  rfl

private theorem branch_5_4 : treeH 10 1 [5, 4] = true := by
  apply check_split
  · exact base_5_4
  apply all_split (n := 0)
  case b => exact branch_1_5_4
  rfl

private theorem branch_4 : treeH 11 7 [4] = true := by
  apply check_split
  · exact base_4
  apply all_split (n := 5)
  case b => exact branch_6_4
  apply all_split (n := 4)
  case b => exact branch_5_4
  apply all_split (n := 3)
  case b => exact branch_4_4
  apply all_split (n := 2)
  case b => exact branch_3_4
  apply all_split (n := 1)
  case b => exact branch_2_4
  apply all_split (n := 0)
  case b => exact branch_1_4
  rfl

private theorem branch_1_1_1_5 : treeH 8 1 [1, 1, 1, 5] = true := by
  apply check_split
  · exact base_1_1_1_5
  apply all_split (n := 0)
  case b => exact branch_1_1_1_1_5
  rfl

private theorem branch_1_1_5 : treeH 9 3 [1, 1, 5] = true := by
  apply check_split
  · exact base_1_1_5
  apply all_split (n := 1)
  case b => exact branch_2_1_1_5
  apply all_split (n := 0)
  case b => exact branch_1_1_1_5
  rfl

private theorem branch_2_1_5 : treeH 9 2 [2, 1, 5] = true := by
  apply check_split
  · exact base_2_1_5
  apply all_split (n := 0)
  case b => exact branch_1_2_1_5
  rfl

private theorem branch_1_5 : treeH 10 4 [1, 5] = true := by
  apply check_split
  · exact base_1_5
  apply all_split (n := 3)
  case b => exact branch_4_1_5
  apply all_split (n := 2)
  case b => exact branch_3_1_5
  apply all_split (n := 1)
  case b => exact branch_2_1_5
  apply all_split (n := 0)
  case b => exact branch_1_1_5
  rfl

private theorem branch_1_2_5 : treeH 9 2 [1, 2, 5] = true := by
  apply check_split
  · exact base_1_2_5
  apply all_split (n := 0)
  case b => exact branch_1_1_2_5
  rfl

private theorem branch_2_5 : treeH 10 3 [2, 5] = true := by
  apply check_split
  · exact base_2_5
  apply all_split (n := 2)
  case b => exact branch_3_2_5
  apply all_split (n := 1)
  case b => exact branch_2_2_5
  apply all_split (n := 0)
  case b => exact branch_1_2_5
  rfl

private theorem branch_3_5 : treeH 10 2 [3, 5] = true := by
  apply check_split
  · exact base_3_5
  apply all_split (n := 1)
  case b => exact branch_2_3_5
  apply all_split (n := 0)
  case b => exact branch_1_3_5
  rfl

private theorem branch_4_5 : treeH 10 1 [4, 5] = true := by
  apply check_split
  · exact base_4_5
  apply all_split (n := 0)
  case b => exact branch_1_4_5
  rfl

private theorem branch_5 : treeH 11 6 [5] = true := by
  apply check_split
  · exact base_5
  apply all_split (n := 4)
  case b => exact branch_5_5
  apply all_split (n := 3)
  case b => exact branch_4_5
  apply all_split (n := 2)
  case b => exact branch_3_5
  apply all_split (n := 1)
  case b => exact branch_2_5
  apply all_split (n := 0)
  case b => exact branch_1_5
  rfl

private theorem branch_1_1_6 : treeH 9 2 [1, 1, 6] = true := by
  apply check_split
  · exact base_1_1_6
  apply all_split (n := 0)
  case b => exact branch_1_1_1_6
  rfl

private theorem branch_1_6 : treeH 10 3 [1, 6] = true := by
  apply check_split
  · exact base_1_6
  apply all_split (n := 2)
  case b => exact branch_3_1_6
  apply all_split (n := 1)
  case b => exact branch_2_1_6
  apply all_split (n := 0)
  case b => exact branch_1_1_6
  rfl

private theorem branch_2_6 : treeH 10 2 [2, 6] = true := by
  apply check_split
  · exact base_2_6
  apply all_split (n := 1)
  case b => exact branch_2_2_6
  apply all_split (n := 0)
  case b => exact branch_1_2_6
  rfl

private theorem branch_3_6 : treeH 10 1 [3, 6] = true := by
  apply check_split
  · exact base_3_6
  apply all_split (n := 0)
  case b => exact branch_1_3_6
  rfl

private theorem branch_6 : treeH 11 5 [6] = true := by
  apply check_split
  · exact base_6
  apply all_split (n := 3)
  case b => exact branch_4_6
  apply all_split (n := 2)
  case b => exact branch_3_6
  apply all_split (n := 1)
  case b => exact branch_2_6
  apply all_split (n := 0)
  case b => exact branch_1_6
  rfl

private theorem branch_1_7 : treeH 10 2 [1, 7] = true := by
  apply check_split
  · exact base_1_7
  apply all_split (n := 1)
  case b => exact branch_2_1_7
  apply all_split (n := 0)
  case b => exact branch_1_1_7
  rfl

private theorem branch_2_7 : treeH 10 1 [2, 7] = true := by
  apply check_split
  · exact base_2_7
  apply all_split (n := 0)
  case b => exact branch_1_2_7
  rfl

private theorem branch_7 : treeH 11 4 [7] = true := by
  apply check_split
  · exact base_7
  apply all_split (n := 2)
  case b => exact branch_3_7
  apply all_split (n := 1)
  case b => exact branch_2_7
  apply all_split (n := 0)
  case b => exact branch_1_7
  rfl

private theorem branch_1_8 : treeH 10 1 [1, 8] = true := by
  apply check_split
  · exact base_1_8
  apply all_split (n := 0)
  case b => exact branch_1_1_8
  rfl

private theorem branch_8 : treeH 11 3 [8] = true := by
  apply check_split
  · exact base_8
  apply all_split (n := 1)
  case b => exact branch_2_8
  apply all_split (n := 0)
  case b => exact branch_1_8
  rfl

private theorem branch_9 : treeH 11 2 [9] = true := by
  apply check_split
  · exact base_9
  apply all_split (n := 0)
  case b => exact branch_1_9
  rfl

theorem short_table : treeH 12 11 [] = true := by
  apply check_split
  · exact base_root
  apply all_split (n := 10)
  case b => exact branch_11
  apply all_split (n := 9)
  case b => exact branch_10
  apply all_split (n := 8)
  case b => exact branch_9
  apply all_split (n := 7)
  case b => exact branch_8
  apply all_split (n := 6)
  case b => exact branch_7
  apply all_split (n := 5)
  case b => exact branch_6
  apply all_split (n := 4)
  case b => exact branch_5
  apply all_split (n := 3)
  case b => exact branch_4
  apply all_split (n := 2)
  case b => exact branch_3
  apply all_split (n := 1)
  case b => exact branch_2
  apply all_split (n := 0)
  case b => exact branch_1
  rfl

#print axioms Runs.short_table
end Runs
