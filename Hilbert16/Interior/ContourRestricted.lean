module

public import Hilbert16.Interior.ContourKernel

@[expose] public section

/-! # Shrinking the common state and parameter radius of a holomorphic germ -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {P A : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup A] [NormedSpace ℂ A] {f : Phase P A → ℂ} {y : P} {r : ℝ}

def Kernel.restrict (K : Kernel f y) (hr : 0 < r) (h : r ≤ K.r) : Kernel f y where
  r := r
  M := K.M
  pos := hr
  bound := K.bound
  hol := K.hol.mono (closedBall_subset_closedBall h)
  size p a z hp ha hz := K.size p a z (hp.trans h) (ha.trans h) (hz.trans h)
  lip p a z w hp ha hz hw := K.lip p a z w (hp.trans h) (ha.trans h) (hz.trans h) (hw.trans h)

end Hilbert16.Interior.Contour

