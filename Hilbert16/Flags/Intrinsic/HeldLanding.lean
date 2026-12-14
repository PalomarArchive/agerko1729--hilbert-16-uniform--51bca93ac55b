module

public import Hilbert16.Flags.Intrinsic.ForwardLanding

@[expose] public section

/-! The prepared test gives the same raw landing along
individual rays and families at a fixed anchor. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Moving RealProfile
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p M R q ε : ℝ} {d k N : ℕ} {P : Profile n ι}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι→ℂ)
attribute [local irreducible] Moving.points
variable [l.NeBot]
section
variable {T : L.Roaming m A R U q 0} {D : L.Deck m ι}
  (h : D.At bg ε T) (hR : R ≤ B) (H : D.Data bg y M A B p d N)
  (G : D.Bounds bg y A B p U ε d) (he : D.Held bg A B p ε d) (hu : U < p) (hU : 2 ≤ U)
local notation "V" => D.shift bg ε 0
include h hR H G he

lemma Held.master_near : ∃ C,∀ᶠ x in T.points 0 (T.zone 0),‖V x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3) ∧
    V x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  obtain ⟨C,_,hC⟩ := he
  have hv := H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small
  exact ⟨C,((hC.and hv).filter_mono (h.late hR)).mono fun _ hx => ⟨hx.1 0 (.inl rfl),(hx.2 0).2⟩⟩

variable {χ ψ : β→ℂ→ι→ℂ} (hχ : D.seed=fun x => predict d (χ x))
  (ht : SolvedTrace P L bg D.a m B y χ ψ) (hk : d ≤ k)
include hu hU hχ ht hk

theorem Held.forward_rays (hv : ∀ᶠ x in m,RayJets y (χ x) (k+2)) :
    ∀ᶠ x in m,(T.D x).moving.ForwardLanding bg y P (D.a x) k (fun _ => χ x) (fun _ => ψ x) := by
  have hk' : 0<k := by have := H.reserve;omega
  obtain ⟨C,hC⟩ := he.master_near h hR H G
  rw [hχ] at hC
  filter_upwards [ht.land_rays H.context hk' D.far hv,h,T.each hC] with x hx ha he
  obtain ⟨a,hx,hw⟩ := hx
  let π := onward.arrives (T.D x) 0
  let X := (address a R bg (predictFrom k (χ x) (ψ x))).reindex π
  let S := (address a R bg (V x)).reindex π
  have hS : (T.D x).moving.Origin 0 S := .of_forall fun _ => ⟨ha.1.symm,ha.2.symm,rfl⟩
  exact forwardLanding_of_held (X:=X) H.context H.ample hU (by linarith [H.room] : U ≤ (d:ℝ))
    hk (fun _ => V x) rfl rfl rfl rfl ((hx R).reindex π) hS rfl rfl rfl rfl
    (onward.real.comp π) (π.eventually hw) he

end

section
variable [m.NeBot] {T : L.Roaming (l ×ˢ m) A R U q 0} {D : L.Deck (l ×ˢ m) ι}
  (h : D.At bg ε T) (hR : R ≤ B) (H : D.Data bg y M A B p d N)
  (G : D.Bounds bg y A B p U ε d) (he : D.Held bg A B p ε d) (hu : U < p) (hU : 2 ≤ U)
  {χ ψ : α × β→ℂ→ι→ℂ} (hχ : D.seed=fun x => predict d (χ x))
  (h₀ : D.a=Prod.fst) (ht : SolvedTrace P L bg Prod.fst (l ×ˢ m) B y χ ψ) (hk : d ≤ k)
local notation "V" => D.shift bg ε 0

include h hR H G he hu hU hχ h₀ ht hk
theorem Held.forward_fibres (hv : ∀ᶠ a in l,Batch m y (fun x => χ (a,x)) (k+2)) :
    ∀ᶠ a in l,(T.fibre a).ForwardLanding bg y P a k (fun x => χ (a,x.1)) (fun x => ψ (a,x.1)) := by
  have hk' : 0<k := by have := H.reserve;omega
  obtain ⟨C,hC⟩ := he.master_near h hR H G
  rw [hχ] at hC
  filter_upwards [ht.land_batches H.context hk' hv,Moving.outer h,T.fibre_each hC] with a hx ha he
  obtain ⟨a',hx,hw⟩ := hx
  let W := T.fibre a
  have π : Tendsto (fun x : (β × ℝ) × ℂ => (x.1.1,x.2)) (W.points 0 (W.zone 0)) (m ×ˢ onward) :=
    (tendsto_fst.comp (W.anchor _ _)).prodMk (T.fibre_onward a 0)
  let X := (addressFamily a' R bg (fun x => predictFrom k (χ (a,x)) (ψ (a,x)))).reindex π
  let S := (addressFamily a' R bg (fun x => V (a,x))).reindex π
  have hS : W.Origin 0 S := by
    filter_upwards [(W.anchor _ _).eventually ha] with x ha
    exact ⟨(congrFun h₀ _).symm.trans ha.1.symm,ha.2.symm,rfl⟩
  exact forwardLanding_of_held (X:=X) H.context H.ample hU (by linarith [H.room] : U ≤ (d:ℝ))
    hk (fun x => V (a,x.1)) rfl rfl rfl rfl ((hx R).reindex π) hS rfl rfl rfl rfl
    (onward.real.comp (T.fibre_onward a 0)) (π.eventually hw) he

end
end Hilbert16.Flags.Layout.Deck
