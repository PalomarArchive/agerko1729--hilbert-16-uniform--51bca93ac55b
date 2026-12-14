module

public import Hilbert16.Flags.ProfileReturns
public import Hilbert16.Flags.Variations.ViewsRefine

@[expose] public section

/-! Registration is preserved under variation of the index, provided
both shifted inputs are represented by one independent target. -/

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
variable [l.NeBot] {Z : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  {G : Set (L.RaySet bg y)} {γ : Type} {μ : Filter γ} {π : γ→β} {u w : γ→Point n (ι→ℂ)}
  {tag : γ→α × ℂ}
local notation "𝓡" => (Outward.triple Z E G)
local notation "𝓣" => (Outward.together Z E G)
local notation "tr" => (fun x => TracePoint.mk (u x) (w x) (tag x))

def PairsAt (R : L.Register bg y) (i : Fin (n+1)) (u w : γ → X) (μ : Filter γ) :=
  ∃ j ∈ R.edge i.val,map (fun x => (coord i (u x),u x,w x)) μ ≤ j.inputs

omit [l.NeBot] in
theorem PairsAt.edge {j : Junction n Y} (h : PairsAt R i j.before j.after j.l)
    (hφ : j.phase =ᶠ[j.l] coord i ∘ j.before) : j ∈ R.restrictions.edge i.val := by
  obtain ⟨k,hk,he⟩ := h
  have hh : (fun x => (j.phase x,j.before x,j.after x)) =ᶠ[j.l] fun x => (coord i (j.before x),j.before x,j.after x) :=
    hφ.mono fun x h => Prod.ext h rfl
  exact ⟨k,hk,le_of_eq_of_le (map_congr hh) he⟩

omit [l.NeBot] in
theorem PairsAt.fewer {Q : L.Register bg y} (h : PairsAt R i u w μ) (hQ : R.Fewer Q) : PairsAt Q i u w μ := by
  obtain ⟨j,hj,ht⟩ := h
  exact ⟨j,hQ.2 _ hj,ht⟩

theorem pool_pairs (ht : Tendsto tr μ ((𝓣).pool i)) (hb : L.SingleBorder y bg i true (map u μ)) :
    PairsAt 𝓡 i u w μ := by
  have hv := ((𝓣).rises i).comp ht
  let j : Junction n Y := ⟨γ,μ,coord i ∘ u,hv,u,w⟩
  have he : (𝓣).Projects i j := ⟨.rfl,tag,le_inf ht (tendsto_comap_iff.mpr hb.le)⟩
  exact ⟨j,⟨.inr ⟨i,rfl,he⟩,i,rfl,true,hb⟩,le_rfl⟩

variable (h : P.Returned bg T y A p Z E G)
  (hu : Carries T A p i (map π μ)) (hw : Carries T A p (prev i) (map π μ))
  (hm : i=0 → ¬ Tendsto T.anchor m l → Tendsto (T.margin 0 ∘ π) μ (𝓝 0))
  (ha : u =ᶠ[μ] P.regained bg T i ∘ π) (hb : w =ᶠ[μ] P.lowerAt bg T i ∘ π)
include h hu hw hm ha hb

theorem Returned.pool_map (hg : tag =ᶠ[μ] fun x => (T.anchor (π x),T.place (π x))) :
    Tendsto tr μ ((𝓣).pool i) := by
  have hx := h.pool hu hw (fun hi ht => tendsto_map'_iff.mpr (hm hi ht))
  refine (hx.comp tendsto_map).congr' ?_
  filter_upwards [ha,hb,hg] with x ha hb hg
  change TracePoint.mk ((𝒂 ∘ π) x) ((𝒃 ∘ π) x) _ = _
  rw [←ha,←hb,←hg]

theorem Returned.pairs_map (hr : Tendsto (height i ∘ u) μ atTop) (hs : L.SingleBorder y bg i side (map u μ)) :
    PairsAt 𝓡 i u w μ := by
  cases side
  · have ht : Tendsto (height i ∘ 𝒂) (map π μ) atTop := tendsto_map'_iff.mpr (hr.congr' (ha.fun_comp _))
    have he : L.SingleBorder y bg i false (map 𝒂 (map π μ)) := by rwa [map_map,←map_congr ha]
    obtain ⟨j,hj,hj'⟩ := h.edge hu hw (fun hi ht => tendsto_map'_iff.mpr (hm hi ht)) ht he
    refine ⟨j,hj,fun U hU => ?_⟩
    have hh : ∀ᶠ x in map π μ,(coord i (𝒂 x),𝒂 x,𝒃 x) ∈ U := hj' hU
    apply eventually_map.mpr
    filter_upwards [ha,hb,eventually_map.mp hh] with x ha hb hx
    rw [ha,hb];exact hx
  exact pool_pairs (h.pool_map hu hw hm ha hb .rfl) hs

end Hilbert16.Flags.Layout.Profile
