module

public import Hilbert16.Flags.Segment.TrackCosts
public import Hilbert16.Flags.Segment.TrackGrowth
public import Hilbert16.Flags.Segment.Site
public import Hilbert16.Flags.Freezing.Jet

@[expose] public section

/-! Values and first derivatives of a sampled formula have
at most a polynomial pole; replacing the derivative by the
frozen holomorphic derivative incurs an allowed cost. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

open Response
variable {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)} {δ : ℝ}
local notation "𝒜" => T.points 0 (T.active i δ)
local notation "x₀" => lowerPoint i ∘ g
local notation "𝒟" => fun x => fderiv ℝ (S.frozen (g x)) (lowerPoint i (g x))
local notation "ℰ" => fun x => fderiv ℝ (S.live-S.frozen (g x)) (lowerPoint i (g x))

theorem Restores.first (h : T.Restores bg i g) (ht : T.Tracks i g)
    {H : Response.Site L i g Prod.snd 𝒜} (ha : Response.Active H bg (lift y))
    (hs : samples L i g Prod.snd bg F S 𝒜) :
    T.PoleGrowth i 0 (T.active i δ) (F ∘ g) ∧
    (i = Fin.last n → T.Growth i 0 (T.active i δ) (F ∘ g)) ∧
    T.PoleGrowth i 0 (T.active i δ) (magnitude 𝒟) ∧ T.Costs i 0 (T.active i δ) (magnitude ℰ) := by
  have he := H.equivalent.mp hs
  have hp := he.1.pair 1
  have hu : ExpBound 𝒜 (Response.cost i g Prod.snd) (F ∘ g) := by
    apply (hp.exp.size 0 (Nat.zero_le _)).of_le
    filter_upwards [he.2,ha.exacts] with x hx ha
    rw [comp_apply,hx.self_of_nhds _ ha rfl,norm_iteratedFDeriv_zero]
    exact le_rfl
  have hv := ht.poleGrowth hu
  refine ⟨hv.1,hv.2,?_,?_⟩
  · obtain ⟨_,_,hp⟩ := hp
    have hu := (H.masks.exp_iff.mpr hp.frozen).size 1 le_rfl
    have hd : ExpBound 𝒜 (Response.cost i g Prod.snd) (magnitude 𝒟) := by
      refine hu.of_le (.of_forall fun x => ?_)
      rw [norm_magnitude,norm_iteratedFDeriv_one]
      exact le_rfl
    exact (ht.poleGrowth hd).1
  obtain ⟨r,hr,C,hC⟩ := hs 1
  apply h.jetCost hr
  filter_upwards [hC,H.cover 1] with x hx hc
  apply hc.reduce hx.error le_rfl (norm_nonneg _)
  rw [norm_magnitude,←norm_iteratedFDeriv_one]
  exact jetSize.single _ _ le_rfl

end Hilbert16.Flags.Layout.Moving
