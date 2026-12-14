module

public import Hilbert16.Flags.Variations.Launch
public import Hilbert16.Flags.Variations.WalkSweep

@[expose] public section

/-! A single upper border suffices to recover the estimates
shared by individual displacements in an outward pool. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response TrialSegment Spectrum Implicit Deck TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
variable {M A B p : ℝ} {d k r : ℕ} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
  {P : Profile n ι} {v : ι→ℂ} {R : L.Register bg y} {W : Set α} {a b : β→Point n (ι→ℂ)}
local notation "𝒂" => (P.regained bg T i)
local notation "𝒃" => (P.lowerAt bg T i)
local notation "S" => (T.sweep bg v (T.heightPow k))
local notation "𝒦" => (discs e (T.heightPow k))
local notation "𝒢" => (fun x => P.arc L bg i v (a x))
local notation "Γ" => (fun x => P.swing L bg i v (b x))
attribute [local irreducible] sampleBorder

local notation "𝓦" => (height i ∘ a)
local notation "𝒅" => (discs e (radiusAt i ∘ a))
local notation "𝒆" => (eligible i a e)
local notation "𝒖" => (uncurry 𝒢)
local notation "𝒘" => (uncurry Γ)

variable [l.NeBot] {Z : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  {G : Set (L.RaySet bg y)} {tag : β→α × ℂ} {j : Junction n (ι→ℂ)}
local notation "𝓡" => (Outward.triple Z E G)
local notation "𝓣" => (Outward.together Z E G)
local notation "Ω" => TracePoint n Y (α × ℂ)
local notation "𝓜" => (discs 𝒆 (radiusAt i ∘ a))

variable {A' : ∀ i : Fin (n+1),Set (Outward.Traced i (ι→ℂ) (α × ℂ))}
local notation "𝒰" => (uncurry (fun x => P.arc L bg i v (j.before x)))
local notation "𝒱" => (uncurry (fun x => P.swing L bg i v (j.after x)))
local notation "ℰ" => (discs j.l (radiusAt i ∘ j.before))
variable (hc : L.FreezeContext M y bg)

theorem pool_pairs_of_border (hg : Tendsto (fun x => TracePoint.mk (a x) (b x) (tag x)) e ((𝓣).pool i))
    (ht : Tendsto a e (L.sampleBorder y bg i true)) (hb : L.SingleBorder y bg i side (map a e)) :
    PairsAt 𝓡 i a b e := by
  have hv := ((𝓣).rises i).comp hg
  let j : Junction n Y := ⟨β,e,coord i ∘ a,hv,a,b⟩
  have he : (𝓣).Projects i j := ⟨.rfl,tag,le_inf hg (tendsto_comap_iff.mpr ht)⟩
  exact ⟨j,⟨.inr ⟨i,rfl,he⟩,i,rfl,side,hb⟩,le_rfl⟩

include hc

theorem Launch.sweep {tag : j.ι → α × ℂ}
    (h : P.Launch Z E G i v j.before j.after tag j.l) (hR : (𝓡).Fewer R)
    (hφ : j.phase =ᶠ[j.l] coord i ∘ j.before) (ht : L.SingleBorder y bg i side (map j.before j.l)) :
    P.Sweep R i v j ℰ := by
  have he : j.l ≤ eligible i j.before j.l :=
    le_inf le_rfl (le_principal_iff.mpr (eventually_map.mp ((hc.broad_input i side).filter_mono ht.le)))
  refine Walk.sweep hc ht hφ h.terminal (h.walk.filter_mono he) fun hu hb => ?_
  exact (h.pairs ℰ (discs.mono_base he) hu side hb).fewer hR

theorem Launch.projected (h : ∀ s ∈ A' i,P.Launch Z E G i v s.j.before s.j.after s.tag s.j.l)
    (hR : (𝓡).Fewer R) (ht : L.SingleBorder y bg i side (map j.before j.l))
    (hp : (Outward.collect (L:=L) (bg:=bg) (y:=y) A').Projects i j) :
    P.Sweep R i v j ℰ := by
  have ha := hp.arrives
  obtain ⟨hφ,τ,hτ⟩ := hp
  have hu := hτ.mono_right inf_le_left
  have hb := eventually_map.mp ((hc.broad_input i side).filter_mono ht.le)
  have hs {Q : Ω → Prop} (hq : ∀ s ∈ A' i,∀ᶠ x in eligible i s.j.before s.j.l,Q (s.j.record s.tag x)) :
      ∀ᶠ x in j.l,Q (j.record τ x) := by
    have hh : ∀ᶠ x in Outward.gather A' i,broadInput i x.before → Q x :=
      (Outward.gathered A').mpr fun s hs => eventually_inf_principal.mp (hq s hs)
    exact ((hu.eventually hh).and hb).mono fun _ h => h.1 h.2
  have hz : i=0 → Tendsto (Prod.snd ∘ j.after) j.l (𝓝 (lift y)) := by
    intro hi V hV
    exact hs (Q:=fun x => x.after.2 ∈ V) (fun s ht => ((h s ht).terminal hi).eventually hV |>.filter_mono inf_le_left)
  have hw : ∀ᶠ x in j.l,P.Walk L bg i v (j.before x) (j.after x) :=
    hs (Q:=fun x => P.Walk L bg i v x.before x.after) fun s ht => (h s ht).walk
  have he : Tendsto (fun x => P.sweptTag L bg i v (j.record τ x.1) x.2) ℰ ((𝓣).pool i) := by
    intro V hV
    refine discs.every.mpr (hs (Q:=fun x => ∀ t,‖t‖ ≤ radiusAt i x.before → P.sweptTag L bg i v x t ∈ V) ?_)
    exact fun s ht => discs.every.mp ((h s ht).pool.eventually hV)
  have hb' := (Walk.border hc ht hw).2
  have hd : Rate ℰ (height i ∘ j.before ∘ Prod.fst) (1/2) (fun x => (𝒰 x).2-(j.before x.1).2) := by
    have hh := ((sample_overlap hc.analytic hc.symm).pull ht.le).large i le_rfl
    intro d hd
    filter_upwards [discs.base.eventually hw,discs.width,discs.base.eventually (hh.eventually_ge_atTop 0)] with x hx hw hh
    exact (hx.2.2 _ hw).2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd.le) hh))
  have hb' := (sample_displacement hc.analytic hc.symm (ha.comp discs.base) (by norm_num : (0:ℝ)<1/2) hd hb'.equalFree).1
  exact Walk.sweep hc ht hφ hz hw fun _ hh =>
    (pool_pairs_of_border (tag:=τ ∘ Prod.fst) he hb' hh).fewer hR

end Hilbert16.Flags.Layout.Profile
