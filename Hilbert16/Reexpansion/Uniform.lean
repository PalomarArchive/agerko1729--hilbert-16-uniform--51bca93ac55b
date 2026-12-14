module

public import Hilbert16.Reexpansion.Records

@[expose] public section

/-! Estimates uniform on a moving set of inputs. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι E : Type*} {l : Filter ι}

def over (l : Filter ι) (s : ι → Set E) := l.bind fun i => map (Prod.mk i) (𝓟 (s i))

theorem over_iff {s : ι → Set E} {p : ι × E → Prop} :
    (∀ᶠ q in over l s, p q) ↔ (∀ᶠ i in l, ∀ y ∈ s i, p (i,y)) := eventually_bind

theorem base (l : Filter ι) (s : ι → Set E) : Tendsto Prod.fst (over l s) l :=
  fun _ h => over_iff.mpr (Eventually.mono h fun _ hi _ _ => hi)

theorem section_limit {s : ι → Set E} {y : ι → E} (h : ∀ᶠ i in l, y i ∈ s i) :
    Tendsto (fun i => (i,y i)) l (over l s) := fun _ h' =>
  ((over_iff.mp h').and h).mono fun _ hi => hi.1 _ hi.2

abbrev overFloor (D : Floor l) (s : ι → Set E) := D.pull (base l s)

variable {D : Floor l} {F : Type*} [NormedAddCommGroup F] {f : ι → F}

theorem _root_.Hilbert16.Elimination.Floor.Moderate.coeff_one (h : D.Moderate f) :
    ∃ k : ℕ, ∀ᶠ i in l, ‖f i‖ * D.r i ^ k ≤ 1 := by
  obtain ⟨k,c,_,hc⟩ := h
  have ht : Tendsto (fun i => c * D.r i) l (𝓝 0) := by simpa using D.zero.const_mul c
  refine ⟨k+1,?_⟩
  filter_upwards [D.pos,hc,ht.eventually (eventually_le_nhds zero_lt_one)] with i hp hc ht
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc hp.le).trans ht

theorem fixed_zero {v : ℕ × ι → F} (hv : (lifts D).Negligible v) :
    ∀ᶠ n in atTop, Tendsto (fun i => v (n,i)) l (𝓝 0) := by
  filter_upwards [(at_depth l).mp (hv 1)] with n hn
  exact squeeze_zero_norm' (hn.mono fun _ hi => hi.trans_eq (pow_one _)) D.zero

/-- A power bound holds on a product neighbourhood of the
anchor and the ordinary base point. This one neighbourhood
also works at every nearby ordinary target. -/
theorem nearby_zero [TopologicalSpace E] {b : E} {v : ℕ × (ι × E) → F}
    (hv : (lifts (D.pull (tendsto_fst : Tendsto Prod.fst (l ×ˢ 𝓝 b) l))).Negligible v) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 b, Tendsto (fun q => v (n,q)) (l ×ˢ 𝓝 y) (𝓝 0) := by
  filter_upwards [(at_depth _).mp (hv 1)] with n hn
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hn
  filter_upwards [eventually_eventually_nhds.mpr hV] with y hy
  apply squeeze_zero_norm' _ (D.zero.comp tendsto_fst)
  filter_upwards [tendsto_fst.eventually hU,tendsto_snd.eventually hy] with q hu hv
  exact (h ⟨hu,hv⟩).trans_eq (pow_one _)

end Hilbert16.Reexpansion
