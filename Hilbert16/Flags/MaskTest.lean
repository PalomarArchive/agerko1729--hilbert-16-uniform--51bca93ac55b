module

public import Hilbert16.Flags.IndexedJets

@[expose] public section

/-! Test the defects at all intermediate heights. The artificial
height ranges from a large multiple of the overhead to the
least available cutoff weight. When there are no cutoffs it
is unbounded even at a fixed input. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}


structure Masks (l : Filter ι) where
  V : ι → ℝ
  large : Tendsto V l atTop
  weights : ι → Finset ℝ
  cheap : ∀ C : ℝ,∀ᶠ i in l,∀ d ∈ weights i,C*V i ≤ d

namespace Masks
variable (M : Masks l)
def U (p : ι × ℝ) := p.2 * M.V p.1
def within := {p : ι × ℝ | ∀ d ∈ M.weights p.1,M.U p ≤ d}
def test := (l ×ˢ (atTop : Filter ℝ)) ⊓ 𝓟 M.within

theorem test_iff {P : ι × ℝ → Prop} :
    (∀ᶠ p in M.test,P p) ↔ ∃ A : ℝ,∀ᶠ i in l,∀ t ≥ A,(i,t) ∈ M.within → P (i,t) := by
  rw [test,eventually_inf_principal,eventually_prod_iff]
  constructor
  · rintro ⟨_,hs,_,ht,h⟩
    obtain ⟨A,ha⟩ := eventually_atTop.1 ht
    exact ⟨A,hs.mono fun i hi t ht => h hi (ha t ht)⟩
  rintro ⟨A,h⟩
  exact ⟨_,h,_,eventually_ge_atTop A,by intro i hi t ht; exact hi t ht⟩

theorem fst : Tendsto Prod.fst M.test l := tendsto_fst.mono_left inf_le_left
theorem snd : Tendsto Prod.snd M.test atTop := tendsto_snd.mono_left inf_le_left

theorem projects {P : ι → Prop} (h : ∀ᶠ p in M.test,P p.1) : ∀ᶠ i in l,P i := by
  obtain ⟨A,h⟩ := M.test_iff.1 h
  filter_upwards [h,M.cheap A] with i h hd
  exact h A le_rfl hd

theorem rises : Tendsto M.U M.test atTop := by
  refine tendsto_atTop_mono' M.test ?_ (M.large.comp M.fst)
  filter_upwards [M.snd.eventually_ge_atTop 1,(M.large.comp M.fst).eventually_ge_atTop 0] with p ho hp
  exact le_mul_of_one_le_left hp ho

def budget (a : ℝ) : Indexed.Budget M.test := ⟨M.U,M.rises,a⟩

theorem moderate {Y : Type} [NormedAddCommGroup Y] {v : ι → Y} :
    Rate M.test M.U 0 (v ∘ Prod.fst) ↔ ∃ C : ℝ,∀ᶠ i in l,‖v i‖ ≤ Real.exp (C*M.V i) := by
  constructor
  · intro h
    obtain ⟨A,ha⟩ := M.test_iff.1 (h (-1) (by norm_num))
    refine ⟨A,?_⟩
    filter_upwards [ha,M.cheap A] with i hi hw
    simpa only [comp_apply,U,neg_neg,one_mul] using hi A le_rfl hw
  rintro ⟨C,h⟩ b hb
  apply M.test_iff.2
  refine ⟨C/(-b),?_⟩
  filter_upwards [h,M.large.eventually_ge_atTop 0] with i hi hv t ht _
  refine hi.trans (Real.exp_le_exp.mpr ?_)
  change C * M.V i ≤ -b*(t*M.V i)
  rw [← mul_assoc,mul_comm (-b) t]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (neg_pos.mpr hb)).mp ht) hv

end Masks


end Hilbert16.Flags.Response
