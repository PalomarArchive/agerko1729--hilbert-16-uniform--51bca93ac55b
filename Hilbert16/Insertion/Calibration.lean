module

public import Hilbert16.Insertion.HeightMove
public import Hilbert16.Flags.ChangeFilter

@[expose] public section

/-! Reanchoring a calibrated sequence preserves the entire test-path rule. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α β γ : Type} {D : System α}

theorem Reanchor.rule {q : ℕ → Space D.f} (R : Reanchor D q) : D.M.SameRule R.shifted.M :=
  ⟨rfl,rfl,rfl⟩

namespace System.Vicinity

def comp {q : β → Space D.f} {l : Filter β} (U : D.Vicinity q l) {r : γ → β} {k : Filter γ}
    (hr : Tendsto r k l) : D.Vicinity (q ∘ r) k :=
  ⟨U.σ ∘ r,U.far.comp hr,U.c,U.snd.comp hr,U.drift.comp hr⟩

theorem motion {a : β → α} {k : Filter β} [k.NeBot] (U : D.Vicinity (read D.f ∘ a) k)
    (ha : ∀ᶠ i in k, a i ∈ active D.f) : Motion D.M (map a k) := by
  have he (j : Fin (D.n+1)) : D.node j ∘ (read D.f ∘ a) =ᶠ[k] D.M.scale j ∘ a :=
    ha.mono fun _ h => (D.spec j).2 _ h
  have ht : Tendsto (D.x ∘ U.σ) k (map D.x atTop) := tendsto_map.comp U.far
  constructor
  · exact fun i => tendsto_map'_iff.mpr ((U.ordered.grows i).congr' (he i))
  · intro i j hij
    exact IsLittleO.of_bound fun _ hr => ((U.ordered.less hij).congr' (he i) (he j)).bound hr
  · intro y hy
    exact ⟨U.c ⟨y,hy⟩,tendsto_map'_iff.mpr (tendsto_pi_nhds.mp U.snd ⟨y,hy⟩)⟩
  · intro i j hi hj hb
    have hb' : Below k (D.M.scale i ∘ a) (D.M.scale j ∘ a) := hb
    obtain ⟨t,hh⟩ := ((U.free_close hi).symm.below.trans hb').trans (U.free_close hj).below
    rcases D.M.heights _ (D.M.index i).2 _ (D.M.index j).2 t with h|h
    · exact h
    obtain ⟨_,hu,hv⟩ := (hh.and (ht.eventually h)).exists
    exact (hu.not_gt hv).elim
  · intro i j hi hj hx
    have he := ((U.free_close hi).logarithm.trans_isLittleO (hx.comp_tendsto ht)).trans_isBigO
      (U.free_close hj).symm.bound
    exact IsLittleO.of_bound fun _ hr => he.bound hr

theorem reanchor {q : ℕ → Space D.f} (U : D.Vicinity q atTop) (h : D.Total) : Nonempty (Reanchor D q) := by
  choose a ha he using fun i => h (q i)
  let u := Ultrafilter.of (map a atTop)
  have ht : Flags.Records u D.f.Decided := by
    refine Flags.Records.finite fun x _ => Flags.Records.finite fun y _ => Flags.Records.all fun j => ?_
    by_cases hb : ∀ᶠ t in (u : Filter α), x t ≤ Real.exp^[j] (y t)
    · exact (Flags.Records.eventually hb).mono fun _ h => .inl h
    push Not at hb
    exact (Flags.Records.eventually hb).mono fun _ h => .inr h
  obtain ⟨σ,hm,hd⟩ := ht.extract (Ultrafilter.of_le _)
  have hu : D.Vicinity (read D.f ∘ (a ∘ σ)) atTop := by
    rw [← comp_assoc,show read D.f ∘ a = q from funext he]
    exact U.comp hm.tendsto_atTop
  exact ⟨h,σ,hm,a ∘ σ,fun _ => he _,hu.motion (Eventually.of_forall fun _ => ha _),hd⟩

end System.Vicinity
end Hilbert16.Insertion
