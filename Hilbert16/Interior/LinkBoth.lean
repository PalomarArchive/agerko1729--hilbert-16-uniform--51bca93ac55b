module

public import Hilbert16.Interior.LinkDShrink
public import Hilbert16.Interior.LinkRelay
public import Hilbert16.Interior.LinkWingRead
public import Hilbert16.Interior.LinkRead
public import Hilbert16.Interior.LinkGate

@[expose] public section

/-! # Reduction of damped argument jets to two diverging clocks -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n : ℕ} {B : Damped Q n} {p : Q} {d : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
  {q : (Fin N → ℝ) →L[ℝ] Point Q n}

theorem Hits.mono {e : ℝ} (h : Hits C q p d) (he : d ≤ e) : Hits C q p e :=
  Filter.Eventually.mono h fun _ h => ⟨h.1.trans he,h.2⟩

omit [FiniteDimensional ℝ Q] in
theorem Good.mono {e : ℝ} {x : Point Q n} (h : Good B d x) (he : d ≤ e) : Good B e x :=
  ⟨h.1,fun t ht => (h.2 t ht).trans he⟩

theorem Hits.bounded (h : Hits C q p d) (hl : Links.low C q L) (hw : Links.low C q W) :
    ∃ M, ∀ᶠ i in atTop, ‖hits C q i‖ ≤ M := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hw
  refine ⟨max (d+‖p‖) (max a b),?_⟩
  filter_upwards [h,ha,hb] with i h ha hb
  obtain ⟨hp,hc,hz⟩ := small_param.mp h.1
  rw [dist_eq_norm] at hp
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add_left hp ‖p‖)
  have hd := (le_add_of_nonneg_right (norm_nonneg p) (a := d)).trans (le_max_left _ (max a b))
  change max (max _ (max _ (max |L (hits C q i)| |W (hits C q i)|))) _ ≤ _
  rw [abs_of_nonneg h.2.1,abs_of_nonneg h.2.2]
  exact max_le (max_le (ht.trans (le_max_left _ _)) (max_le (hc.trans hd)
    ((max_le_max ha hb).trans (le_max_right _ _)))) (hz.trans hd)

def Both (B : Damped Q n) (p : Q) :=
  ∃ e > (0:ℝ), ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Elimination.Flagged z)
    (q : (Fin N → ℝ) →L[ℝ] Point Q n), Hits C q p e →
    (∀ᶠ u in near C (Point Q n), Good B e (arg C q u)) →
    Proxy C (L ∘ q) (W ∘ q) → Proxy C (W ∘ q) (L ∘ q) →
    Bridge.Clock C (L ∘ q ∘ C.back) → Bridge.Clock C (W ∘ q ∘ C.back) →
    ∀ l, Bridge.Reads C (Bridge.directions (endpoint B.F) l ∘ q ∘ C.back) Bridge.sourceRings

theorem supply (hb : B.weighted = false) (hr : Bridge.ordinary B.toBox)
    (h : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0))
    (hh : Both B p) :
    ∃ O K ρ, ∃ G : B.Kit O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧
      Bridge.Code {a | a.Channels Bridge.sourceRings} (G.domain Domain.whole).U (endpoint B.F) := by
  obtain ⟨e,he,hh⟩ := hh
  obtain ⟨H⟩ := stable B h
  obtain ⟨G⟩ := wing B h hr.1
  let r := min e (min H.ε (roomSize B G))
  have hr : 0 < r := lt_min he (lt_min H.pos (roomSize_pos B G))
  have he : r ≤ e := min_le_left _ _
  have hH : r ≤ H.ε := (min_le_right _ _).trans (min_le_left _ _)
  have hG : r ≤ roomSize B G := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d,hd,hs,hK⟩ := collar_near hb h hu hp hr
  obtain ⟨O,K,ρ,T,ho,hm,hc,hp,hρ⟩ := small_root h hu hp (half_pos hd)
  let a := Bridge.rootAtom T hc.isClosed Domain.whole
  have hpos (x : Point Q n) (hx : x ∈ a.box) : 0 < L x ∧ 0 < W x := by
    obtain ⟨_,_,hL,hW,_⟩ := (Model.mem_domain O T.pos _).mp ((T.mem_domain _ _).mp hx).1
    refine ⟨hL,?_⟩
    change 0 < x.1.2.2.2
    simpa [Damped.encode,Model.slots,hb] using hW
  refine ⟨O,K,ρ,T,ho,hm,WithRatios.code (a := a) (v := L) (w := W) ?_ hpos⟩
  intro N z C q hi hv₁ hv₂ l
  have hf := model_hits T hb hp hρ hi
  have hd' := (half_lt_self hd).trans_le hs
  have hR := hf.good hd (half_lt_self hd) hK
  have hl : ∀ᶠ i in atTop, 0 ≤ L (hits C q i) := Filter.Eventually.mono hf fun _ hi => hi.2.1
  have hw : ∀ᶠ i in atTop, 0 ≤ W (hits C q i) := Filter.Eventually.mono hf fun _ hi => hi.2.2
  rcases growth C q L hl with h₁|h₁ <;> rcases growth C q W hw with h₂|h₂
  · obtain ⟨M,hM⟩ := hf.bounded h₁ h₂
    exact Bridge.Atom.bounded_channels q hi hM l
  · obtain ⟨A,hp,ha,ht⟩ := hf.low L hl h₁
    have hv := hd'.trans_le hH
    exact (high_damping B H hb A h₂.some ht (hp.trans_lt hv) (ha.trans_lt hv)
      (hR.mono fun _ h => h.mono hH)).read l
  · obtain ⟨A,hp,ha,_⟩ := hf.low W hw h₂
    have hv := (hd'.trans_le hG).trans_le (roomSize_le B G)
    exact (high_length B G hb A h₁.some (hp.trans_lt hv) (ha.trans_lt hv)
      (hR.mono fun _ h => h.mono hG)).read l
  exact hh C q (hf.mono (hd'.le.trans he)) (hR.mono fun _ h => h.mono he) hv₁ hv₂ h₁.some h₂.some l

end Hilbert16.Interior.Links.Relax
