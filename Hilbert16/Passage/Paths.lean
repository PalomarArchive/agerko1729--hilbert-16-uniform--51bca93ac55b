module

public import Hilbert16.Passage.Collars
public import Hilbert16.Flags.PathBand

@[expose] public section

/-! Application of the fixed-path estimate to holomorphic tests. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i : Fin (n+1)} {M K A B C U ε J T p W : ℝ} {N : ℕ}

def extent (M : ℝ) := 4 / (Passage.fixedExponent M / 2)

lemma extent_pos (M : ℝ) : 0 < extent M := div_pos (by norm_num) (half_pos (Passage.fixed_pos M))

lemma Request.larger (h : Request M C U ε J K N) (he : 0 < ε) {K' : ℝ} (hk : K ≤ K') :
    Request M C U ε J K' N :=
  ⟨h.fixed.trans hk,h.height.trans hk,h.upper,h.polynomial,h.order,h.large.trans hk,h.collar.trans hk,
    h.margin.trans (mul_le_mul_of_nonneg_right hk he.le)⟩

lemma forward_slab [l.NeBot] (B Y : ℝ) (i : Fin (n+1)) (hW : 0 < W) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b →
      L.SlabData a b i (envelope (-B) (L.rate a b (prev i))) (L.path a b i) (-B) W := by
  obtain ⟨_,_,hs⟩ := L.forward_estimate (B+1) Y 2 1 (show prev i ≤ prev i from le_rfl)
  obtain ⟨_,_,ht⟩ := L.forward_estimate (B+1) Y W 1 (show i ≤ i from le_rfl)
  have hw : 0 < (1:ℝ)/(W+1) := by positivity
  filter_upwards [hs 1 one_pos,ht (1/(W+1)) hw,L.forward_rates (B+1) Y] with a hs ht hd b hb
  have hp (j : Fin (n+1)) (z : ℂ) (hz : -B ≤ z.re) : 0 < L.rate a b j z.re := by
    have hh := (hd b hb _ (by linarith : -(B+1) ≤ z.re) j).1
    unfold rate
    linarith [hh.lower,hh.large]
  refine ⟨fun z hz hm => ⟨by linarith,(lt_div_iff₀ (hp _ z hz)).mpr hm⟩,?_,?_⟩
  · intro z hz hm
    have hh := (hs b hb z ⟨by linarith,(le_div_iff₀ (hp _ z hz)).mpr (by linarith)⟩).phase_error
    have h := abs_sub_abs_le_abs_sub (L.path a b (prev i) z).im (z.im * L.rate a b (prev i) z.re)
    rw [abs_mul,abs_of_pos (hp _ _ hz)] at h
    linarith
  intro z hz hm
  have hh := ht b hb z ⟨by linarith,(le_div_iff₀ (hp _ z hz)).mpr hm⟩
  have he : (1:ℝ)/(W+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨hh.analytic.differentiableAt,hh.real_error.trans he,hh.phase_error.trans ?_⟩
  rw [one_div_mul_eq_div,div_le_one (by positivity)]
  linarith

variable {L} {a : α} {b : Fin (n+1) → ℂ → ℂ} {G : Expansion.Level} {S : Gluing.Terms ℂ}
  {P : CauchyGreen.Band} {ψ : ℂ → ℂ} {d : ℝ}

/-- A fixed-path criterion allowing a nonholomorphic original coordinate. -/
theorem Along.targets (D : L.Along a b M A B C U ε N i T) (Q : Request M C U ε J K N)
    (he : 0 < ε) (hC : 2 ≤ C) (hp : p ∈ Icc 2 U) (hP : P.f = L.path a b (prev i))
    (hL : P.L = L.sideFn a b (prev i) A p)
    (hs : ∀ z ∈ P.W, L.FirstSector a b B C (prev i) z)
    (hw : L.SlabData a b i P.O ψ d (extent M))
    (hd : L.DefectList a b A B C U ε J i P.W S) (hg : GlueBounds P G S) (F : L.CollarData a b i) :
    G.Targets F.collars := by
  let K' := max K (2*extent M)
  obtain ⟨H,hM,hK,_,hC',hO⟩ := D.passage (Q.larger he (show K ≤ K' from le_max_left _ _)) hp hP hL hs hd hg
  have hspan : H.span = extent M := by unfold Passage.span Passage.κ; rw [hM]; rfl
  exact H.collar_targets (hC' ▸ hC) (by rwa [hO,hspan])
    (by rw [hK,hspan]; exact le_max_right _ _) F

/-- The holomorphic flag geometry and cost comparisons hold for all
the tests at a sufficiently late anchor. Only the analytic estimates
on the glued function and the list of its defects remain as inputs. -/
theorem Fixed.forward_targets [l.NeBot] (H : L.Fixed M) (hi : i ≠ 0) (hA : M ≤ A)
    (he : 0 < ε) (hU : 2 ≤ U) (hC : 2 ≤ C) (B Y J : ℝ) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U,
      ∃ P : CauchyGreen.Band, P.f = L.path a b (prev i) ∧ P.L = L.sideFn a b (prev i) A p ∧
        P.O = envelope (-B) (L.rate a b (prev i)) ∧ P.D = P.O ∧ P.b = -B ∧ P.δ = 0 ∧
        P.v = L.sideLevel a b (prev i) A p ∧ ∃ F : L.CollarData a b i,
        ∀ (G : Expansion.Level) (S : Gluing.Terms ℂ),
          L.DefectList a b A (B+1) C U ε J i P.W S → GlueBounds P G S → G.Targets F.collars := by
  obtain ⟨K,N,Q⟩ := exists_request M C U ε J hU he
  filter_upwards [H.along (B := B+1) (Y := Y) (C := C) (T := 0) hi hA Q.polynomial he,
    L.holomorphic_band (prev i) B Y U (H.pos.le.trans hA) 1 le_rfl,
    L.forward_slab B Y i (extent_pos M)] with a hD hP hw b hb p hp
  let D := hD b hb
  obtain ⟨P,h₁,h₂,h₃,h₄,_,h₅,h₆,h₇,_,hs⟩ := hP b hb p hp
  have hm (z) (hz : z ∈ P.W) : L.FirstSector a b (B+1) C (prev i) z := by
    obtain ⟨hu,hv,ha⟩ := hs z hz
    have ht : -(B+1) ≤ z.re := by linarith
    rw [h₁] at ha
    exact ⟨ht,((le_div_iff₀ ((D.track.log _).speed_pos ht)).mp hv).trans hC,ha⟩
  have ha := hw b hb
  rw [← h₃] at ha
  exact ⟨P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,D.collarData hC i,fun G S hd hg =>
    D.targets Q he hC hp h₁ h₂ hm ha hd hg (D.collarData hC i)⟩

end Hilbert16.Flags.Layout

