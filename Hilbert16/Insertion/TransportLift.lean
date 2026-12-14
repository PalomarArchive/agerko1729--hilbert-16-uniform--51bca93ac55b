module

public import Hilbert16.Insertion.Prescribed
public import Hilbert16.Insertion.SignedWidth

@[expose] public section

/-! Use the same insertion, independent variables and node formulas
after moving the old graph and correcting the other inputs. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags Reexpansion
variable {α : Type} {B : Box} {D : System α} {E : System (α × ℝ)}
  (G : StateGraph D B) (A : Addition D.f E.f) (p : ℕ → Space E.f)

structure TransportLift where
  L : HitFloor
  base : Reanchor D (G.push ∘ B.atHit)
  newPoint : Reanchor E (p ∘ base.σ)
  sequence : ∀ i, newPoint.x i = (base.x (newPoint.σ i),clock L (base.σ (newPoint.σ i)))

theorem transport_lift (he : E.Total) (t : E.Vicinity p atTop)
    (hp : ∀ i, A.old (p i) = G.push (B.atHit i))
    (hv : Tendsto (A.logWidth E.M.valid ∘ p) atTop atTop) :
    Nonempty (TransportLift G p) := by
  choose a ha h using fun i => he (p i)
  let b := fun i => (a i).1
  have h₀ : read D.f ∘ b = G.push ∘ B.atHit := by
    funext i
    rw [comp_apply,← A.project (a i),h,comp_apply,hp]
  have ht : Tendsto (read D.f ∘ b) atTop (D.box.free ×ˢ 𝓝 G.c) := by rw [h₀]; exact G.goes.comp B.hits
  have hs : Shifted D b G.c := ⟨Eventually.of_forall fun i => A.active_fst (ha i),
    tendsto_fst.comp ht,tendsto_snd.comp ht⟩
  obtain ⟨σ,hσ,hd⟩ := hs.subseq
  have hk : map (b ∘ σ) atTop ≤ map b atTop := by rw [← map_map]; exact map_mono hσ.tendsto_atTop
  let R : Reanchor D (G.push ∘ B.atHit) := ⟨G.total,σ,hσ,b ∘ σ,fun _ => congrFun h₀ _,hs.motion hk,hd⟩
  obtain ⟨T,hT⟩ := shifted_representatives (a := a ∘ R.σ) he (t.comp R.inc.tendsto_atTop)
    (Eventually.of_forall fun _ => ha _) (funext fun i => h _)
  let l := A.logWidth E.M.valid
  let L : HitFloor := ⟨fun i => Real.exp (-l (p i)),Eventually.of_forall fun _ => Real.exp_pos _,
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv)⟩
  have h₁ (i) : clock L i = (a i).2 := by
    change -Real.log (Real.exp (-l (p i))) = _
    rw [Real.log_exp,neg_neg,← h i]
    exact (A.log_spec E.M.valid).2 _ (ha i)
  exact ⟨⟨L,R,T,fun i => by rw [hT,h₁]; rfl⟩⟩

namespace TransportLift
variable {G p} (J : TransportLift G p)

abbrev lift : GraphLift G (clock J.L) :=
  ⟨J.base,⟨J.newPoint.σ,J.newPoint.inc,J.newPoint.shifted,A,J.sequence⟩⟩

theorem hit (i) : (J.lift A).E.box.atHit i = p ((J.lift A).σ i) := J.newPoint.hit i

theorem width : (J.lift A).T.logWidth = A.logWidth E.M.valid := by
  exact E.equal (A.log_spec J.newPoint.shifted.M.valid) (A.log_spec E.M.valid)

theorem scales (a : Exponent (E.n+1)) :
    (J.lift A).graph.W.monomial a = E.W.monomial a ∘ (J.lift A).push := by
  rw [StateGraph.mono,J.newPoint.mono]
  rfl

end TransportLift
end Hilbert16.Insertion
