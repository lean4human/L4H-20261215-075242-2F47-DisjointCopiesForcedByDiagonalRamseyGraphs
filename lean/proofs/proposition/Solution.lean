import Target
import Packing

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have p : (Burr.flock (Burr.ramsey / 6) Burr.G).IsContained Burr.F :=
    h 6 Burr.G 1 70 Burr.F (by decide) (by decide) Burr.host
  have small := Burr.sparse _ p
  have big := Burr.twelve
  omega
