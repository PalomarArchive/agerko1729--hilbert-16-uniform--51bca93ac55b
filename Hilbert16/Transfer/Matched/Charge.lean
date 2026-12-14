module

public import Hilbert16.Transfer.Matched.Approach
public import Hilbert16.Transfer.Matched.Expansion

@[expose] public section

/-! Error to arbitrary fixed charge for the root channel. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {C d : ℝ}

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ}
namespace Approach
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {x : α → Input P n} {e : α → Bool} {a : α → ℂ}
  {γ : ℝ} (A : Approach l Y κ (fun i => (x i).2.2) γ) {F : Source U p f}
include A

lemma priceG (F : Source U p f) (d : ℝ) : Saves l Y d (fun i => totalG F (κ i)) :=
  (A.err (F.scene.rows .value true) d).add (A.err (F.scene.rows .integral true) d)

lemma windowG (F : Source U p f) : ∀ᶠ i in l,WindowG F (κ i) := by
  filter_upwards [A.order (F.scene.rows .value true),A.order (F.scene.rows .integral true),
    ((A.priceG F 1).zero one_pos).eventually_le_const (by norm_num : (0:ℝ)<1/100)] with i h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma driftG (s d : ℝ) (hs : 0 < s) : Saves l Y d (fun i => marginG s (κ i) ‖Q (x i).2.2‖) := by
  let M := 2*Transfer.Sector.Root.Site.extra s*(3200*Law.tax)
  have hm : 0 ≤ M := by have := Transfer.Sector.Root.Site.extra_pos hs; have := Law.tax_one; unfold M; positivity
  have ht := ((A.grow 21 hm).prod (A.width.scale 120)).prod ((A.cutoff d).scale (4*(3200*Law.tax)^2))
  have he (i) : 2*(Transfer.Sector.Root.Site.extra s*(21+Real.log ‖Q (x i).2.2‖)*(3200*Law.tax)) =
      M*(21+Real.log ‖Q (x i).2.2‖) := by unfold M; ring
  simpa only [marginG,he] using ht

theorem root (hr : R ≤ F.D.r/8) (ht : ∀ᶠ i in l, Regular F E up (e i) C R (κ i) (x i))
    (hb : ∀ᶠ i in l, (G C E up f R).Safe (x i,a i) ∧ ‖a i‖ ≤ R) (k : ℕ) :
    Saves l Y ((k+1)*γ) (fun i => ‖(G C E up f R).finish (x i,a i)-mtrG F up (e i) (κ i) (x i) (a i) k‖) := by
  let d := (k+1)*γ
  have hp := ((A.driftG U.s d U.pos).add ((A.priceG F d).scale (1+5*Real.exp (upperG F)))).scale 2
  have hv : Saves l Y γ (fun i => Real.exp (-(L (x i).2.2).re)*(2*Real.exp (upperG F))) := by
    simpa only [one_mul,neg_one_mul,mul_comm (2*Real.exp (upperG F))] using (A.delay zero_le_one).scale (2*Real.exp (upperG F))
  have he := ((hp.add ((hv.scale 3).pow k)).scale F.D.r)
  refine he.mono ?_
  filter_upwards [ht,hb,A.windowG F,(hv.zero A.pos).eventually_le_const (by norm_num : (0:ℝ)<1/6)] with i h₁ h₂ h₃ h₄
  exact ⟨norm_nonneg _,h₁.matched h₃ h₂.1 h₂.2 hr h₄ k⟩

end Approach
end Hilbert16.Interior.Contour

