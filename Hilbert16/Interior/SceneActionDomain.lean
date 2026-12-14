module

public import Hilbert16.Interior.SceneAffineLabel

@[expose] public section

/-! # Action inequalities on the independent endpoint domain -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Frame
open Dulac

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P) (g : P →L[ℝ] ℝ)

def clamp : Frame P := by
  let h := fun w : P × Plane => 2*g w.1
  have hh (w) : AnalyticAt ℝ h w := analyticAt_const.mul ((g.analyticAt _).comp analyticAt_fst)
  let E := D.region.restrict (fun w => D.t w + h w) (fun w hw => (D.analytic_t w hw).add (hh w))
  let F := E.restrict (fun w => D.t w - h w) (fun w hw => (D.analytic_t w hw.1).sub (hh w))
  exact ⟨F,D.t,D.z,fun w hw => D.analytic_t w hw.1.1,fun w hw => D.analytic_z w hw.1.1⟩

theorem mem_clamp (x : P × Plane) :
    x ∈ (D.clamp g).region.U ↔ x ∈ D.region.U ∧ 0 < D.t x ∧ |g x.1 / D.t x| < 1/2 := by
  change ((x ∈ D.region.U ∧ 0 < D.t x+2*g x.1) ∧ 0 < D.t x-2*g x.1) ↔ _
  constructor
  · rintro ⟨⟨hx,hu⟩,hv⟩
    have ht : 0 < D.t x := by linarith
    refine ⟨hx,ht,?_⟩
    rw [abs_div,abs_of_pos ht,div_lt_iff₀ ht,abs_lt]
    constructor <;> linarith
  rintro ⟨hx,ht,he⟩
  rw [abs_div,abs_of_pos ht,div_lt_iff₀ ht,abs_lt] at he
  exact ⟨⟨hx,by linarith [he.1]⟩,by linarith [he.2]⟩

variable {D} {p : P} {V : Plane → Plane} {S : Set Plane}

theorem Regular.clamp (h : D.Regular p V S)
    (he : ∀ u ∈ S, 0 < D.time p u ∧ |g p / D.time p u| < 1/2) :
    (D.clamp g).Regular p V S :=
  ⟨h.open_U,fun u hu => (D.mem_clamp g _).mpr ⟨h.sub u hu,he u hu⟩,h.av,h.inc,h.transverse⟩

end Hilbert16.Interior.Frame

namespace Hilbert16.Interior.Bridge.Framed

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {D : Frame P}

theorem clamp (h : Framed D) (g : P →L[ℝ] ℝ) : Framed (D.clamp g) := by
  have hu : (D.clamp g).region.U ⊆ D.region.U := fun _ hx => hx.1.1
  refine ⟨?_,h.t.mono hu,h.z.mono hu⟩
  have hk : Formula D.region.U (fun w => 2*g w.1) := (Code.const 2).mul (Code.first.apply g)
  dsimp only [Frame.clamp]
  apply Margins.restrict _ ((h.t.sub hk).mono inter_subset_left)
  exact h.region.restrict (h.t.add hk)

end Hilbert16.Interior.Bridge.Framed
