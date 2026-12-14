module

public import Hilbert16.Elimination.Directional

@[expose] public section

/-! Exact centre restriction or quantitative visibility (§8.89, step 4). -/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ}

def w (A : B.Axis) (F : B.Scalar) (m i : ℕ) : ℝ :=
  vertical (A.field F) (m-1) (A.rest.atHit i,A.z i)

def restrict (C : A.Contacts F m) : A.rest.Scalar := A.field F ∘ C.chart.centre

def Transverse (C : A.Contacts F m) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop,
    A.w F m i ≠ 0 ∧ κ * |A.w F m i|^(2*m.factorial) ≤ C.H (A.rest.atHit i)

theorem w_limit (C : A.Contacts F m) : Tendsto (A.w F m) atTop (𝓝 0) :=
  (C.low (m-1) (by have := C.order; omega)).comp (A.rest.hits.prodMk A.z_limit)

theorem centre_sub (C : A.Contacts F m) (hi : B.Isolated F) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hw : ∀ i, A.w F m (σ i) = 0) : (A.rest.sub σ hσ).Isolated (restrict C) := by
  have he := C.chart.anchor A.rest.hits A.z_limit (w_limit C)
  filter_upwards [hσ.tendsto_atTop.eventually he,hσ.tendsto_atTop.eventually (A.isolated hi)] with i he hi
  have hv : vertical (A.field F) (m-1) (A.rest.atHit (σ i),A.z (σ i)) = 0 := hw _
  rw [hv] at he
  exact C.chart.isolated_centre he.1
    (show C.chart.restore (A.rest.atHit (σ i),0) ∈ _ by rwa [he.2])

theorem alternatives (C : A.Contacts F m) (hi : B.Isolated F) :
    (∃ (σ : ℕ → ℕ) (hσ : StrictMono σ), (∀ i, A.w F m (σ i) = 0) ∧
      (A.rest.sub σ hσ).Isolated (restrict C)) ∨ Transverse C := by
  by_cases hn : ∀ᶠ i in atTop, A.w F m i ≠ 0
  · right
    let D := C.along A.rest.hits A.z_limit
    have hz : ∀ᶠ i in atTop, D.field i = 0 ∧ D.w i ≠ 0 :=
      ((A.isolated hi).mono fun _ hi => hi.1).and hn
    obtain ⟨δ,κ,_,hk,he⟩ := D.visible hz
    exact ⟨κ,hk,hn.and (he.mono fun _ h => h.2)⟩
  left
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hw : ∀ i, A.w F m (σ i) = 0 := fun i => not_ne_iff.mp (hs i)
  exact ⟨σ,hσ,hw,centre_sub C hi hσ hw⟩

theorem Transverse.positive {C : A.Contacts F m} (h : Transverse C) :
    ∀ᶠ i in atTop, 0 < C.H (A.rest.atHit i) := by
  obtain ⟨κ,hk,h⟩ := h
  exact h.mono fun _ hi => (mul_pos hk (pow_pos (abs_pos.mpr hi.1) _)).trans_le hi.2

end Hilbert16.Elimination.Box.Axis
