module

public import Hilbert16.Insertion.TransferPower
public import Hilbert16.Insertion.FilterJets

@[expose] public section

/-! Normalize two nearby numerators at different points. The loss
is the cost of the denominator, independent of the jet order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}

variable {f g p q : V → ℝ} {L : Floor l} {N : ℕ}
def Dampens (l : Filter ι) (U : ι → ℝ) (x : ι → V) (k : ℕ) (p : V → ℝ) :=
  ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = p ∧ JetRate l U x 0 k 0 g

theorem Dampens.pull {K : Type*} {t : Filter K} {σ : K → ι} (hm : Dampens l U x k p)
    (hs : Tendsto σ t l) : Dampens t (U ∘ σ) (x ∘ σ) k p := by
  intro n hn
  obtain ⟨g,he,hg⟩ := hm n hn
  exact ⟨g,he,rate_pull hg hs⟩

theorem JetGap.regular_division (ht : Tendsto U l atTop) (hn : a < b)
    (hp : Sharp l U a (p ∘ x))
    (hv : JetRate l U x 0 k a p) (hf : JetRate l U x 0 k a f)
    (hg : JetRate l U y 0 k c g) (hq : JetRate l U y 0 k d q)
    (he : JetGap l U x y k b f g) (hr : JetGap l U x y k b p q) :
    Jets l U (b-a) x y k (f/p) (g/q) := by
  have hs := hp.ratio ht one_ne_zero (sharp_ratio (v := q ∘ y) hp ht hn hr.value)
  exact (he.pair ht hn.le hf hg).quotient ht (hr.pair ht hn.le hv hq) hp.nonzero hs.nonzero hp.inverse hs.inverse

open Reexpansion (clock time)
theorem normalized_jets (hn : (N:ℝ) < b) (hp : IntervalPower L N (p ∘ x))
    (hw : Dampens l (clock L) x k p) (hf : JetRate l (clock L) x 0 k 0 (f/p))
    (he : Jets l (clock L) b x y k f g) (hr : Jets l (clock L) b x y k p q) :
    Jets l (clock L) (b-N) x y k (f/p) (g/q) := by
  apply jets_descent
  intro u hu
  obtain ⟨a,ha,hp⟩ := hp.sharp u hu
  have ht := (time L).mono_left hu
  have hs : Tendsto id (u : Filter ι) l := tendsto_id.mono_left hu
  have hv := many_roots ht hp.rate (hw.pull hs)
  have hj := (rate_pull hf hs).bilin hv ht (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_add] at hj
  have he' := jets_pull he hs
  have hr' := jets_pull hr hs
  have hg : JetRate (u : Filter ι) (clock L) x 0 k a f := by
    cases k with
    | zero => exact hj.value.congr (hp.nonzero.mono fun i hi => div_mul_cancel₀ _ hi)
    | succ k =>
      refine hj.congr ?_
      filter_upwards [hp.nonzero,hv.2.1] with i hi hz
      exact (hz.self_of_nhds.continuousAt.tendsto.eventually_ne hi).mono fun z hz => div_mul_cancel₀ _ hz
  exact jets_weaken (JetGap.regular_division ht (ha.2.trans_lt hn) hp hv hg
    (PairRate.of_jets he').right (PairRate.of_jets hr').right (JetGap.compared he') (JetGap.compared hr'))
    (sub_le_sub_left ha.2 _)

end Hilbert16.Insertion
