module

public import Hilbert16.Flags.SeamLanding
public import Hilbert16.Flags.FibrePath
public import Hilbert16.Flags.Intrinsic.DelaySampling

@[expose] public section

/-! A prescribed raw predictor can be read on the same zones
as the master after a small increase of the side exponent. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Transfer Complexify Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} (T : L.Moving m A B U p r)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (P : Profile n ι) (a : α) (k : ℕ)
  (χ ψ : β→ℂ→ι→ℂ)
local notation "ρ" => (fun x => predictFrom k (χ x) (ψ x))
local notation "m₀" => T.points 0 (T.zone 0)
local notation "Y" => (ι→ℂ)
attribute [local irreducible] points

def ForwardLanding :=
  Tendsto (Complex.re ∘ Prod.snd) m₀ atTop ∧
  ∃ X : L.TargetFamily m₀ B («Y»:=ι→ℂ),X.anchor = (fun _ => a) ∧ X.place=Prod.snd ∧ X.ord=uncurry ρ ∧
    X.background = (fun x j => bg j ∘ ρ x.1) ∧ P.Landing bg y X (χ ∘ Prod.fst) k ∧
    (∀ᶠ x in m₀,∀ᶠ z in 𝓝 x.2,ρ x.1 z-ψ x.1 z ∈ P.offsets) ∧
    ∀ i δ,δ ∈ Ioc (0:ℝ) 1 → ∀ η,δ < η → T.points 0 (T.active i δ) ≤ X.part A (U+1) i η

variable [m.NeBot] {T bg y P a k χ ψ} {X S : L.TargetFamily (T.points 0 (T.zone 0)) B («Y»:=ι→ℂ)} {M C : ℝ} {d : ℕ}

lemma ForwardLanding.delay (h : T.ForwardLanding bg y P a k χ ψ) (v : ℕ) :
    (T.delay v).ForwardLanding bg y P a k χ ψ := by
  obtain ⟨hu,X,ha,hp,ho,hb,hl,hv,hx⟩ := h
  let e : Tendsto id ((T.delay v).points 0 ((T.delay v).zone 0)) m₀ := tendsto_id.mono_left (T.delay_le v _ _)
  refine ⟨hu.comp e,X.reindex e,ha,hp,ho,hb,hl.reindex e,e.eventually hv,?_⟩
  intro i δ hd η he
  exact le_inf (((T.delay v).active_zone i δ 0).trans ((T.delay v).zone_le (Fin.zero_le i) 0))
    ((T.delay_le v _ _).trans ((hx i δ hd η he).trans inf_le_right))

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hU : 2 ≤ U) (hd : U ≤ (d:ℝ))
include hc hA hU hd
lemma Origin.raw_part (h : T.Origin 0 S) (hs : S.Sampling bg y d) (hr : S.Shift X d)
    (i : Fin (n+1)) {δ η : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) (he : δ < η) :
    T.points 0 (T.active i δ) ≤ X.part A (U+1) i η := by
  obtain ⟨w⟩ := hs.attains hc.analytic hc.symm
  have he' := T.zone_le (Fin.zero_le i) 0
  have hr' := (T.active_zone i δ 0).trans he'
  let π := tendsto_id.mono_left he'
  have hs : T.Origin i (S.reindex π) := h.filter_mono he'
  let τ := tendsto_id.mono_left hr'
  exact le_inf hr' (le_principal_iff.mpr ((hr.reindex τ).active (w.reindex τ)
    (hc.fixed.pos.le.trans hA) hU (lt_add_one U) hd hδ.1.le he (hs.active hδ)))

theorem forwardLanding_of_held (hk : d ≤ k) (u : β→ℂ→Y)
    (ha : X.anchor = fun _ => a) (hp : X.place=Prod.snd) (ho : X.ord=uncurry ρ) (hb : X.background=fun x j => bg j ∘ ρ x.1)
    (hl : P.Landing bg y X (χ ∘ Prod.fst) k)
    (h₀ : T.Origin 0 S) (hs : S.anchor=X.anchor) (ht : S.place=X.place)
    (h₁ : S.ord=uncurry u) (h₂ : S.background=fun x j => bg j ∘ u x.1)
    (hv : Tendsto (Complex.re ∘ Prod.snd) m₀ atTop)
    (hw : ∀ᶠ x in m₀,∀ᶠ z in 𝓝 x.2,ρ x.1 z-ψ x.1 z ∈ P.offsets)
    (he : ∀ᶠ x in m₀,‖u x.1 x.2-predict d (χ x.1) x.2‖ ≤ C*|x.2.im|^(d+3) ∧
       u x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] predict d (χ x.1) ∘ ofReal) :
    T.ForwardLanding bg y P a k χ ψ := by
  have hd' : 0 < d := Nat.cast_pos.mp (show 0 < (d:ℝ) by linarith)
  have h := hl.lower hd' hk
  obtain ⟨F,hF⟩ := h.seed.recedes
  have hx : X.Sampling bg y d := ⟨_,F,hF,h.target⟩
  obtain ⟨C',hC⟩ := h.seed.accurate
  have hh : (S.ord-X.ord) =O[m₀] (fun x => |(X.place x).im|^(d+3)) := by
    rw [hp,h₁]
    rw [hp] at hC
    refine IsBigO.of_bound (C+C') ?_
    filter_upwards [he,hC] with x he hC
    rw [Real.norm_of_nonneg (by positivity),add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (predict d (χ x.1) x.2) _).trans
      (add_le_add he.1 ((norm_sub_rev _ _).trans_le hC))
  have hs' : S.Sampling bg y d ∧ X.Shift S d := by
    refine hx.retarget hc.analytic hs ht ?_ ?_ hh
    · rw [h₁,h₂,ht,hp];exact .of_forall fun _ _ _ => rfl
    rw [h₂,hb,hp]
    filter_upwards [he] with x he j _
    filter_upwards [he.2] with t he
    change bg j (u x.1 t) = bg j (predictFrom k (χ x.1) (ψ x.1) t)
    simp only [comp_apply,predict_axis] at he
    rw [he,predictFrom_axis]
  exact ⟨hv,X,ha,hp,ho,hb,hl,hw,fun i _ hδ _ he => h₀.raw_part hc hA hU hd hs'.1 hs'.2.symm i hδ he⟩

end Hilbert16.Flags.Layout.Moving
