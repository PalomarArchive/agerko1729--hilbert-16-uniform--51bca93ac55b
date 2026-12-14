module

public import Hilbert16.Flags.FibreAligned
public import Hilbert16.Flags.FibreControl

@[expose] public section

/-! Embed each corrected target into a fixed-anchor test at
half its real abscissa. This leaves room for any fixed delay. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
local notation "Y" => (ι→ℂ)
local notation "z" => TargetFamily.place X
local notation "θ" => TargetFamily.anchor X
local notation "u" => re ∘ z
local notation "w" => TargetFamily.ord X
local notation "ψ" => interpolant y X φ d
local notation "χ" => state g (fun _ => a) ψ
local notation "Q" => (fun x => request d (φ x) (z x) (w x))

variable [l.NeBot] {D : L.Deck (l ×ˢ m) ι} {A M p R₀ U q s ε δ η : ℝ}
    {T : L.Roaming (l ×ˢ m) A R₀ U q 0} {t : ℕ} {π : γ→β}
open Moving TargetFamily
local notation "𝓤" => SProd.sprod m (atTop : Filter ℝ)
local notation "𝓣" => Moving.fibre T a
local notation "ρ" => (fun x => Deck.shift D bg ε 0 (a,π x))
local notation "P₀" => aligned X bg ρ


def locate (X : L.TargetFamily μ B («Y»:=Y)) (π : γ→β) (x : γ) :=
  ((π x,(X.place x).re / 2),X.place x)

local notation "b₀" => locate X π
variable (ha : X.anchor =ᶠ[μ] (fun _ => a)) (ht : Tendsto (Complex.re ∘ X.place) μ atTop)
    (hπ : Tendsto π μ m) (h₀ : T.d=(fun _ => s)) (hf : D.ForwardAt bg T ε r a)

omit [Fintype ι] [l.NeBot] in
include hπ ht in
lemma locate_arrives : Tendsto (Prod.fst ∘ b₀) μ 𝓤 := hπ.prodMk (ht.atTop_div_const two_pos)

omit [Fintype ι] [l.NeBot] in
include h₀ ht in
lemma locate_stage (t : ℕ) : ∀ᶠ x in μ,(𝓣).stage t (b₀ x).1 ≤ (z x).re := by
  filter_upwards [ht.eventually_ge_atTop (max (2*s) (20*t))] with x hx
  change max (T.d (a,π x)) ((z x).re / 2) + 10*t ≤ (z x).re
  rw [h₀]
  change max s ((z x).re / 2) + 10*t ≤ (z x).re
  change max (2*s) (20*t) ≤ (z x).re at hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  rw [max_eq_right (by linarith)]
  linarith

include hf ha ht hπ h₀
lemma locate_active (h : P.Landing bg y X φ d) (hc : L.FreezeContext M y bg)
    (hv : X.Shift P₀ r) (hA : M ≤ A) (hp : 2≤p) (hq : p<q) (hr : p ≤ (r:ℝ))
    (hδ : 0 ≤ δ) (hη : δ < η) (hη' : η ≤ 1) (i : Fin (n+1)) (t : ℕ) :
    Tendsto b₀ (X.part A p i δ) ((𝓣).points t ((𝓣).active i η)) := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  obtain ⟨H⟩ := h.target.attains hC hc.analytic hc.symm univ_mem
  have hs : X.part A p i δ ≤ μ := inf_le_left
  have hh : Tendsto id (X.part A p i δ) μ := tendsto_id.mono_left hs
  have hg := (hv.reindex hh).active (H.reindex hh) (hc.fixed.pos.le.trans hA) hp hq hr hδ hη
    (part_here («P»:=X) (i:=i))
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ((locate_arrives ht hπ).mono_left hs),tendsto_principal.mpr ?_⟩
  filter_upwards [hg,ha.filter_mono hs,(hπ.eventually hf.master).filter_mono hs,
    (locate_stage (a:=a) (π:=π) ht h₀ t).filter_mono hs] with x hg ha hm ht
  change z x ∈ L.targetActive (θ x) (Deck.background bg (D.shift bg ε 0) (a,π x)) A B q i η at hg
  rw [ha] at hg
  change z x ∈ L.targetActive a _ _ _ _ _ _ at hg
  have h' : z x ∈ L.targetActive ((𝓣).a (b₀ x).1) ((𝓣).b (b₀ x).1) A B q i η := by
    change z x ∈ L.targetActive (T.a (a,π x)) (T.b (a,π x)) A B q i η
    rw [hm.1,hm.2];exact hg
  have hu := ((𝓣).back _ _).le.trans ht
  refine ⟨⟨((𝓣).D _).zone_of ⟨hu,h'.1.1.2⟩ h'.1.2,fun j hj hz => ?_⟩,ht⟩
  have hz := (((𝓣).D _).core_iff ⟨hδ.trans_lt hη,hη'⟩).mp hz
  exact h'.2 j hj ⟨⟨h'.1.1.1,hz.1.2⟩,hz.2⟩

end Hilbert16.Flags.Layout.Profile

