module

public import Hilbert16.Insertion.First.Coefficient
public import Hilbert16.Insertion.JetTest

@[expose] public section

/-! Transfer the limiting analytic germs along an ordinary
linear map, even if the two families of test points are distinct. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace JetTest
variable {B D : Box} {f : B.Scalar} {g : B.Y → ℝ} (Q : D.Y →L[ℝ] B.Y)
    {u v : D.Scalar} {p : ℕ → B.X × B.Y} {x : ℕ → D.X × D.Y}

def transferred (Q : D.Y →L[ℝ] B.Y) (g : B.Y → ℝ) (y : D.Y) := g (B.b + Q (y-D.b))

theorem transferred_axial (k : ℕ) (a : D.Y) :
    axial (transferred Q g) k a D.b = axial g k (Q a) B.b := by
  simp only [axial,transferred,add_sub_cancel_left,map_smul]

theorem transferred_profile {E : D.Axis} (h : Q E.dir = 0) :
    E.profile (transferred Q g) = fun _ => g B.b := by
  funext t
  have he : E.read (E.b,t) - D.b = (t-E.t) • E.dir := by
    rw [← E.read_coords D.b]
    change E.origin + E.e (E.b,t) - (E.origin + E.e (E.b,E.t)) = (t-E.t) • E.e (0,1)
    rw [add_sub_add_left_eq_sub,← map_sub,← map_smul]
    simp
  change g (B.b + Q (E.read (E.b,t) - D.b)) = _
  rw [he,map_smul,h,smul_zero,add_zero]

theorem ordinary_of_compare (h : B.Limits f g) (hp : Tendsto p atTop B.ranges) (hu : Smooth D u)
    (hd : ∀ k a, Tendsto (fun i => D.sampleJet u k a i - axial f k (0,Q a) (p i)) atTop (𝓝 0)) :
    Ordinary D u (transferred Q g) := by
  have he : AnalyticAt ℝ (fun y => B.b + Q (y-D.b)) D.b :=
    analyticAt_const.add ((Q.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  refine ⟨hu,h.ordinary.comp_of_eq he (by simp),fun k a => ?_⟩
  rw [transferred_axial]
  have ht : Tendsto (fun i => axial f k (0,Q a) (p i)) atTop (𝓝 (axial g k (Q a) B.b)) := by
    refine ((h.jets k (Q a)).comp hp).congr' (.of_forall fun i => ?_)
    change axial (fun y => f ((p i).1,y)) k (Q a) (p i).2 = axial f k (0,Q a) (p i)
    rcases p i with ⟨z,y⟩
    unfold axial
    congr 2
    funext t; simp
  simpa only [sub_add_cancel,zero_add] using (hd k a).add ht

theorem Ordinary.fixed {L : Set D.Axis} (h : Ordinary D u (transferred Q g))
    (hz : ∀ E ∈ L, Q E.dir = 0) : Fixed L u :=
  ⟨h.controlled,fun E hE => h.independent (.of_forall (congrFun (transferred_profile Q (hz E hE))))⟩

theorem ordinary_of_affine_jets {U : ℕ → ℝ} (ht : Tendsto U atTop atTop) (h : B.Limits f g)
    (hp : Tendsto p atTop B.ranges) (hu : Smooth D u)
    (hl : ∀ a, ∀ᶠ i in atTop, (fun t : ℝ => v (x i + t • (0,a))) =ᶠ[𝓝 0]
      fun t => f (p i + t • (0,Q a)))
    (he : ∀ k,∃ b > 0, Implicit.Jets atTop U b D.atHit x k u v) :
    Ordinary D u (transferred Q g) := by
  apply ordinary_of_compare Q h hp hu
  intro k a
  obtain ⟨b,hb,he⟩ := he k
  refine (rate_zero (axial_gap he ht (0,a)) ht hb).congr' ?_
  filter_upwards [hl a] with i hi
  rw [sample_full]
  exact congrArg (_ - ·) (hi.iteratedDeriv_eq k)

end JetTest
end Hilbert16.Insertion
