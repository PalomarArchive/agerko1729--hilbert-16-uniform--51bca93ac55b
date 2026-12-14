module

public import Hilbert16.Flags.Variations.SidePaired

@[expose] public section

/-! Fixed exponential precision implies every finite order
of angular precision. These orders pass to unions of tests
even when the original rates vary. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder
variable {u v : β → Point n (ι→ℂ)} {a : ℝ}
local notation "𝓦" => (height i ∘ u)
local notation "𝓣" => (fun x => |Complex.im (recoveredPlace (u x))|)


/-- One pointwise condition valid for every positive exponential rate.
The angular inequality need only be checked for finitely many
powers on each contributing family. -/
def Allowance (i : Fin (n+1)) (u v : X) := ∀ k : ℕ,
  ‖v.2-u.2‖ ≤ |(recoveredPlace u).im|^k ∨ ‖v.2-u.2‖ ≤ Real.exp (-((k:ℝ)+1)⁻¹*height i u)

omit [l.NeBot] [Fintype ι] in
lemma angular_power {E : Type} [NormedAddCommGroup E] {w : β→E} (hu : Tendsto 𝓦 m atTop)
    (ht : Rate m 𝓦 0 (fun x => (𝓣 x)⁻¹)) (hn : ∀ᶠ x in m,(recoveredPlace (u x)).im ≠ 0)
    (ha : 0 < a) (hv : Rate m 𝓦 a w) (k : ℕ) : ∀ᶠ x in m,‖w x‖ ≤ 𝓣 x ^ k := by
  have h : Rate m 𝓦 a (fun x => ‖w x‖*((𝓣 x)⁻¹)^k) :=
    hv.mul_slow (ht.slow_pow hu _) (.of_forall fun _ => by rw [norm_mul,norm_norm])
  filter_upwards [(h.vanishesAt hu ha).eventually_le_const one_pos,hn] with x hx hn
  rwa [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos (abs_pos.mpr hn) _)] at hx

omit [l.NeBot] in
theorem ExponentialGap.allowance (h : L.ExponentialGap bg i u v m) (hu : SideGrowth y i u m) :
    ∀ᶠ x in m,Allowance i (u x) (v x) := by
  obtain ⟨_,a,ha,hv⟩ := h.rate hu.large
  obtain ⟨N,hN⟩ := exists_nat_gt a⁻¹
  have hs : ((N:ℝ)+1)⁻¹ < a := by
    apply (inv_lt_comm₀ (by positivity) ha).mpr
    linarith
  have hh : ∀ᶠ x in m,∀ k : Fin N,‖(v x).2-(u x).2‖ ≤ 𝓣 x ^ k.val :=
    eventually_all.mpr fun k => angular_power hu.large hu.cost hu.off ha hv k.val
  filter_upwards [hh,hv _ hs,hu.large.eventually_ge_atTop 0] with x hx he hu k
  by_cases hk : k<N
  · exact .inl (hx ⟨k,hk⟩)
  have ht : (N:ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
  right
  refine he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) hu))
  gcongr

include hc

theorem FreezeContext.allowed_power (k : ℕ) :
    ∀ᶠ w in ℬ,∀ z,Allowance i w z → ‖z.2-w.2‖ ≤ |(recoveredPlace w).im|^k := by
  let b := ((k:ℝ)+1)⁻¹
  have hb : 0<b := by unfold b;positivity
  have hu : Tendsto (height i) ℬ atTop := (sample_overlap hc.analytic hc.symm).large i le_rfl
  have hs : Rate ℬ (height i) b (fun x => Real.exp (-b*height i x)) := by
    intro c h
    filter_upwards [hu.eventually_ge_atTop 0] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h.le) hx)
  obtain ⟨h₁,h₂⟩ := hc.recovered_height i side
  filter_upwards [angular_power (u:=id) hu h₁ h₂ hb hs k] with x hx w hw
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hx
  exact (hw k).elim id (fun h => h.trans hx)

theorem FreezeContext.allowance (hu : Tendsto u m ℬ)
    (he : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j)
    (ha : ∀ᶠ x in m,Allowance i (u x) (v x)) : Tendsto v m ℬ := by
  intro S hS
  have hh : ∀ᶠ w in ℬ,∀ z,Allowance i w z → L.rebuild bg (w.1,z.2) ∈ S := by
    unfold sampleBorder
    intro γ r _ d B C p P Q h ht hp
    have h₁ := h.single ht hp i side
    obtain ⟨k,e,he,hk⟩ := h₁.enlarge hc
    have h₂ := (hc.allowed_power k).filter_mono h₁.le
    filter_upwards [eventually_map.mp (hk S (he.le hS)),eventually_map.mp h₂] with x hx hz v hv
    exact hx _ (hz _ hv)
  change ∀ᶠ x in m,v x ∈ S
  filter_upwards [hu.eventually hh,he,ha] with x hx he ha
  have h : L.rebuild bg ((u x).1,(v x).2) = v x :=
    (L.rebuild_balanced _ _).unique he.1 rfl (fun j hj => (L.regenerated_free bg hj _).trans (he.2 j hj))
  rw [← h];exact hx _ ha

end Hilbert16.Flags.Layout
