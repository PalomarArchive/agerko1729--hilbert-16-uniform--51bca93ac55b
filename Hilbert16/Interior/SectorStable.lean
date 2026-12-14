module

public import Hilbert16.Interior.SectorVary
public import Hilbert16.Interior.SectorEmbed

@[expose] public section

/-! # Transporting separated expansions to displaced arguments -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Canvas
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout g m q} {r : Fin (n+1)}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {c : Fin (q+1) → X → ℂ} {J : Set Y} {K : Set X}
  {V : L.View bg J r} {D : Pivots L r}
namespace Gauge
variable (G : Gauge D V) {y : Y} {b : ℝ}
    {F : Interior.Contour.Site × Y → ℂ} {A : Y → ℂ}

def Stable (b : ℝ) (F : Interior.Contour.Site × Y → ℂ) (A : Y → ℂ) :=
  ∀ {β : Type} {a : Filter β} [a.NeBot] {f : Frame β} {q : ℕ} {H : Layout f a q}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    {bg : Fin (q+1) → X → ℂ} {K : Set X} {t : Fin (q+1)} {V' : H.View bg K t} {D' : Pivots H t}
    (G' : Gauge D' V') {p : X → Y}, IsOpen K → AnalyticOnNhd ℂ p K → MapsTo p K J →
      G'.delta = G.delta ∘ p → G'.optional = G.optional ∘ p → (D'.t=0 → 2*b < D'.u) →
      ∃ T : Tree q X (q+1),T.root = (fun w => F (G'.site w,p w.2)) ∧ T.centerValue = A ∘ p ∧
        H.Family bg K T ∧ H.SideTree bg K T le_rfl ∧ ∃ M,H.FreezingOnTree M bg K T le_rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in
theorem uniform (hj : J ∈ 𝓝 y) (ht : D.t=0 → 2*b < D.u) (hs : G.Stable b F A) :
    L.UniformAction y (G.endpt F) A := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  let d := liftBG c Y
  have h₀ (i) (hi : H.dep i) : AnalyticAt ℂ (d i) (x,y) := (hc i hi).comp_of_eq analyticAt_fst rfl
  obtain ⟨K,hK,ho,hk,W⟩ := window_view R V.dep h₀ ((continuous_snd.tendsto (x,y)).eventually hj)
  have hp : AnalyticOnNhd ℂ (Prod.snd : X × Y → Y) K := fun _ _ => analyticAt_snd
  have hv : MapsTo Prod.snd K J := fun _ h => hk h
  let T := G.embed (W:=W) R hR hp hv
  let p : (X × Y) × Point q (X × Y) → Y := Prod.snd ∘ shiftOrd
  have he : T.vary.optional = G.optional ∘ p := funext fun u => (T.vary_optional u).trans (G.embed_optional R hR hp hv _)
  obtain ⟨E,hE,hg,hu,hw,M,hf⟩ := hs T.vary (p:=p) (shiftDomain_open ho)
    (fun u _ => analyticAt_snd.comp (analytic_shiftOrd u)) (fun _ h => hv h.2) rfl he
    (fun h => ht ((D.embed_zero R hR).mp h))
  have hval : E.root = (G.endpt F ∘ R.project Prod.snd) ∘ shiftPoint := by
    rw [hE]; funext w
    rw [T.vary_site,G.embed_site (W:=W) R hR hp hv]
    rfl
  have hz : H.JetDisplaced (cleanBG H d) (x,y) (G.endpt F ∘ R.project Prod.snd) (A ∘ Prod.snd) :=
    ⟨E,⟨_,shiftDomain_mem hK,hu.development hw,hu.clean,0,M,hf.since 0⟩,EventuallyEq.of_eq hval,EventuallyEq.of_eq hg⟩
  exact hz.change (.of_forall fun u i hi => congrFun (cleanBG_dep i hi) u)

end Gauge
end Hilbert16.Flags.Layout.Canvas
