import Order7Split
import Order7Run.M0078
import Order7Run.M0079
import Order7Run.M0080
import Order7Run.M0141

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1817 : nodeE 7 [2, 894, 421668, 208198296] [3, 1302, 566244, 246787128] [2, 3, 2, 0, 1, 2, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1166, 495652, 228321944], [3, 1302, 566244, 246787128], [3, 2, 3, 2, 0, 1, 2, 3])]
    (by decide +kernel) ⟨t1816, trivial⟩

theorem t1821 : nodeE 6 [2, 932, 449104, 223068608] [4, 1644, 683208, 286788816] [1, 3, 0, 1, 2, 3] = true :=
  nodeE_split 6 (by decide) [([2, 932, 449104, 223068608], [4, 1644, 683208, 286788816], [2, 1, 3, 0, 1, 2, 3])]
    (by decide +kernel) ⟨t1820, trivial⟩

theorem t1826 : nodeE 6 [2, 894, 421668, 208198296] [4, 1642, 678644, 282443128] [3, 0, 1, 1, 2, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1200, 515304, 236850912], [4, 1642, 678644, 282443128], [3, 3, 0, 1, 1, 2, 3])]
    (by decide +kernel) ⟨t1825, trivial⟩

theorem t1830 : nodeE 6 [1, 552, 304704, 168196608] [4, 1604, 651208, 267572816] [1, 1, 1, 1, 2, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1164, 491976, 225501840], [4, 1604, 651208, 267572816], [4, 1, 1, 1, 1, 2, 3])]
    (by decide +kernel) ⟨t1829, trivial⟩

theorem t1832 : nodeE 6 [1, 552, 304704, 168196608] [3, 1262, 534244, 227571128] [2, 1, 1, 1, 2, 3] = true :=
  nodeE_split 6 (by decide) [([1, 552, 304704, 168196608], [3, 1262, 534244, 227571128], [2, 2, 1, 1, 1, 2, 3])]
    (by decide +kernel) ⟨t1831, trivial⟩

theorem t1838 : nodeE 5 [2, 1058, 560740, 297750824] [6, 2524, 1068488, 455142256] [0, 0, 0, 3, 3] = true :=
  nodeE_split 5 (by decide) [([4, 1742, 794668, 377754200], [6, 2524, 1068488, 455142256], [4, 0, 0, 0, 3, 3])]
    (by decide +kernel) ⟨t1837, trivial⟩

theorem t1845 : nodeE 7 [7, 2854, 1225772, 554793208] [5, 2356, 1115360, 530418688] [3, 4, 4, 1, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([7, 2854, 1225772, 554793208], [5, 2356, 1115360, 530418688], [2, 3, 4, 4, 1, 0, 0, 4])]
    (by decide +kernel) ⟨t1844, trivial⟩

theorem t1851 : nodeE 7 [6, 2400, 1030608, 473701824] [4, 1936, 938960, 456330688] [4, 4, 2, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([7, 2672, 1104592, 493825472], [4, 1936, 938960, 456330688], [3, 4, 4, 2, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1850, trivial⟩

theorem t1855 : nodeE 7 [5, 2096, 941080, 448570448] [4, 1936, 938960, 456330688] [4, 2, 3, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([7, 2640, 1089048, 488817744], [4, 1936, 938960, 456330688], [4, 4, 2, 3, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1854, trivial⟩

theorem t1858 : nodeE 7 [4, 1826, 870772, 431266904] [4, 1936, 938960, 456330688] [2, 3, 3, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([5, 2098, 944756, 451390552], [4, 1936, 938960, 456330688], [3, 2, 3, 3, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1857, trivial⟩

theorem t1861 : nodeE 7 [5, 2132, 964408, 459919520] [4, 1936, 938960, 456330688] [3, 3, 3, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2404, 1038392, 480043168], [4, 1936, 938960, 456330688], [3, 3, 3, 3, 2, 0, 0, 4]), ([5, 2132, 964408, 459919520], [4, 1936, 938960, 456330688], [2, 3, 3, 3, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1859, t1860, trivial⟩

end SevenDeck.Order7.Run
