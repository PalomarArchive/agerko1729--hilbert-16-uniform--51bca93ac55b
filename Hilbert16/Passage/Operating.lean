module

public import Hilbert16.Passage.Window

@[expose] public section

/-! Preparation of the large-slope window. All choices in this file
precede the point at which the collar estimate is requested. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Defects

variable {G : ℂ → ℂ} {Ω W : Set ℂ}

def restrict (E : Defects W G) (h : Ω ⊆ W) : Defects Ω G where
  q := E.q
  support := E.support
  cost := E.cost
  c := E.c
  k := E.k
  hc := E.hc
  hk := E.hk
  exponential i z hz hi := E.exponential i z (h hz) hi
  defect z hz := E.defect z (h hz)

end Hilbert16.CauchyGreen.Defects

namespace Hilbert16.Flags.Layout.Passage

open Set Topology Filter Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {z : ℂ} {d : ℝ} {ψ : ℂ → ℂ}

/-- Multiplier allowing both boundary decay and interior defects. -/
def smallRate := min 1 (min (H.multiple H.steep / 1024) (H.rate / (factor H.K + 1))) / Real.exp 6

lemma small_pos : 0 < H.smallRate := by
  unfold smallRate
  have := H.pos
  have := H.multiple_pos H.steep
  have := factor_nonneg H.K
  positivity

lemma small_bounds : H.smallRate ≤ 1 ∧ H.smallRate * Real.exp 6 ≤ H.multiple H.steep / 1024 ∧
    H.smallRate * Real.exp 6 * (factor H.K + 1) ≤ H.rate := by
  have ht : H.smallRate * Real.exp 6 =
      min 1 (min (H.multiple H.steep / 1024) (H.rate / (factor H.K + 1))) :=
    div_mul_cancel₀ _ (Real.exp_ne_zero _)
  have hu := (le_min_iff.mp ht.le)
  exact ⟨(le_mul_of_one_le_right H.small_pos.le (Real.one_le_exp (by norm_num))).trans hu.1,
    (le_min_iff.mp hu.2).1,(le_div_iff₀ (by linarith [factor_nonneg H.K])).mp (le_min_iff.mp hu.2).2⟩

def tubeRate := H.smallRate * (Real.sinh H.κ * Real.cos 1)
def decayRate := min H.tubeRate (H.multiple H.steep / 1024)

lemma decay_pos : 0 < H.decayRate := by
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
  exact lt_min (mul_pos H.small_pos (mul_pos (Real.sinh_pos_iff.mpr H.κ_pos) hc))
    (div_pos (H.multiple_pos _) (by norm_num))

def tubeBudget := Real.exp H.bounds.budget + 2 * (Maximum.correctionConstant *
  (H.bounds.E.q * H.bounds.E.M) * Real.exp (-H.P.b) * (1 + H.P.w))

def prefactor := max H.bounds.budget H.tubeBudget

/-- The logarithmic proxy is holomorphic on the wide window, which
may cross the side of the faster band. -/
structure Wide (H : L.Passage a b i G) (ψ : ℂ → ℂ) (d : ℝ) : Prop where
  outer : ∀ z ∈ H.closedWindow d, z ∈ H.P.O ∧ H.Central z
  hol : ∀ z ∈ H.closedWindow d, DifferentiableAt ℂ ψ z
  real_error : ∀ z ∈ H.closedWindow d, |(ψ z).re - L.realPath a b i z.re| ≤ 1
  imag_error : ∀ z ∈ H.closedWindow d, |(ψ z).im - z.im * L.rate a b i z.re| ≤ 1

structure Operating (H : L.Passage a b i G) (ψ : ℂ → ℂ) (d : ℝ) extends H.Wide ψ d where
  forward : -H.B ≤ d
  active : ∀ u, d ≤ u → H.Active H.steep u
  large : ∀ u, d ≤ u → 64 ≤ L.realPath a b i u
  cost : ∀ z ∈ H.closedWindow d, ∀ k, z ∈ H.bounds.E.support k →
    H.smallRate * Real.exp 6 * L.junctionWeight a b i z.re ≤ H.bounds.E.cost k z

lemma operating (hw : H.Wide ψ d) (hK : 2*H.span ≤ H.K) :
    ∃ d', H.Operating ψ d' := by
  obtain ⟨_,_,_,_,_,hc⟩ := H.defects.estimates H.along H.request one_pos one_pos (le_refl 0)
    one_pos (le_refl 0)
  obtain ⟨D,hc⟩ := Gluing.eventually_far.mp hc
  obtain ⟨e,he⟩ := eventually_atTop.mp ((eventually_ge_atTop (max (-H.B) (max d D))).and
    ((H.active H.steep_pos.le).and ((H.along.grows i).eventually_ge_atTop 64)))
  have hp := (max_le_iff.mp (he e le_rfl).1)
  have hs : H.closedWindow e ⊆ H.closedWindow d :=
    fun _ hz => ⟨((le_max_left _ _).trans hp.2).trans hz.1,hz.2⟩
  refine ⟨e,⟨fun z hz => hw.outer z (hs hz),fun z hz => hw.hol z (hs hz),
    fun z hz => hw.real_error z (hs hz),fun z hz => hw.imag_error z (hs hz)⟩,hp.1,
    fun u hu => (he u hu).2.1,fun u hu => (he u hu).2.2,?_⟩
  intro z hz k hk
  obtain ⟨ho,ht⟩ := hw.outer z (hs hz)
  have hm := (he _ hz.1).2.1.mem_band ho (.inl ht)
  obtain ⟨t,ht',hk',hcost⟩ := H.represents.listed k
  obtain ⟨_,X,hX⟩ := hc z hm (((le_max_right _ _).trans hp.2).trans hz.1) t ht' (hk' ▸ hk)
  have ht'' := hX.tube (by have hh := hz.2.1; unfold height at hh; linarith) (H.window_slope hp.1 hz)
  have hg := (Real.exp_pos _).trans_le hX.envelope
  rw [hcost]
  exact (mul_le_mul_of_nonneg_left ht'' (mul_nonneg H.small_pos.le (Real.exp_pos _).le)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right H.small_bounds.2.2 hg.le)

namespace Operating
variable {H} (D : H.Operating ψ d)
include D

lemma mem (hz : z ∈ H.closedWindow d) : z ∈ H.P.W :=
  (D.active _ hz.1).mem_band (D.outer _ hz).1 (.inl (D.outer _ hz).2)

lemma direct (hz : z ∈ H.closedWindow d) :
    Nonempty (G.Direct z (Real.exp (fixedExponent H.M * L.realPath a b i z.re)) H.bounds.budget) :=
  (D.active _ hz.1).central (D.outer _ hz).1 (D.outer _ hz).2

lemma in_ray (hz : z ∈ H.closedWindow d) : -H.B ≤ z.re := D.forward.trans hz.1

lemma junction_pos (hz : z ∈ H.closedWindow d) :
    0 < L.junctionWeight a b i z.re := (H.along.track.log i).weight_pos (D.in_ray hz)

end Operating
end Hilbert16.Flags.Layout.Passage

