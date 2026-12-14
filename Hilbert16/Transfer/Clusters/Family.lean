module

public import Hilbert16.Transfer.Clusters.Actual

@[expose] public section

/-! A family of cluster transfers. The same normally convergent
series defines the real endpoint and its joint complex extension. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}

structure Family (L : Letters I) (J : Set Y) where
  A : ℝ
  M : ℝ
  B : L.Budget A M
  g : Y → I → ℂ
  u : Y → ℂ
  openJ : IsOpen J
  hg : ∀ i, AnalyticOnNhd ℂ (fun y => g y i) J
  hu : AnalyticOnNhd ℂ u J
  fits : ∀ y ∈ J, B.Fits (g y)
  small : ∀ y ∈ J, ‖u y‖ ≤ 1

namespace Family
variable (F : Family L J) {y : Y}

def mode (x : (ℂ × ℂ) × Y) : Mode L := ⟨F.g x.2,x.1.1,x.1.2⟩
def endpt (x : (ℂ × ℂ) × Y) := (F.mode x).endpt (F.u x.2)
def amp (w : List I) (y : Y) := L.coeff (F.g y) w * (F.u y)^L.order w

lemma term (x : (ℂ × ℂ) × Y) (w : List I) :
    (F.mode x).read w 0 (F.u x.2) = F.amp w x.2 * kernel (L.costs w) x.1 := by
  rw [Mode.initial]
  unfold amp mode
  ring

lemma eq_sum (x : (ℂ × ℂ) × Y) :
    F.endpt x = ∑' w, F.amp w x.2 * kernel (L.costs w) x.1 := tsum_congr (F.term x)

lemma amp_hol (hy : y ∈ J) (w : List I) : AnalyticAt ℂ (F.amp w) y := by
  have ht : AnalyticAt ℂ (fun y => L.coeff (F.g y) w) y := by
    induction w with
    | nil => exact analyticAt_const
    | cons i w ih => exact (analyticAt_const.mul (F.hg i _ hy)).mul ih
  exact ht.mul ((F.hu _ hy).fun_pow _)

lemma amp_bound (hy : y ∈ J) (w : List I) :
    ‖F.amp w y‖*(F.M^w.length/w.length.factorial) ≤ F.B.weightOf w := by
  have hp := F.B.mpos
  rw [amp,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (F.B.bound (F.fits _ hy) _)
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (F.small _ hy))

lemma term_bound (hy : y ∈ J) {T : ℝ} (he : L.Axis c z F.A T) (w : List I) :
    ‖F.amp w y * kernel (L.costs w) (c,z)‖ ≤ F.B.weightOf w := by
  rw [← F.term ((c,z),y) w]
  exact (Mode.Site.initial (S := F.mode ((c,z),y)) he (F.small y hy)).read_bound (F.fits y hy) w

theorem sums (hy : y ∈ J) {T : ℝ} (he : L.Axis c z F.A T) :
    HasSum (fun w => F.amp w y*kernel (L.costs w) (c,z)) (F.endpt ((c,z),y)) := by
  rw [F.eq_sum]
  exact (F.B.summable.of_norm_bounded (F.term_bound hy he)).hasSum

theorem norm (hy : y ∈ J) {T : ℝ} (he : L.Axis c z F.A T) :
    ‖F.endpt ((c,z),y)‖ ≤ ∑' w, F.B.weightOf w :=
  (F.sums hy he).norm_le_of_bounded F.B.summable.hasSum (F.term_bound hy he)

def domain := interior {x : ℂ × ℂ | ∃ T, L.Axis x.1 x.2 F.A T}

theorem analytic : AnalyticOnNhd ℂ F.endpt (F.domain ×ˢ J) := by
  have eq : F.endpt = fun x => ∑' w, F.amp w x.2*kernel (L.costs w) x.1 := funext F.eq_sum
  rw [eq]
  refine AnalyticSeries.on_open (isOpen_interior.prod F.openJ) F.B.summable
    (fun w x hx => ((F.amp_hol hx.2 w).comp analyticAt_snd).mul ((entire _ _).comp analyticAt_fst)) ?_
  intro w x hx
  obtain ⟨T,he⟩ := interior_subset hx.1
  exact F.term_bound hx.2 he w

end Family
end Hilbert16.Transfer.Cluster

