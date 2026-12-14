module

public import Hilbert16.Flags.Intrinsic.RawFlank
public import Hilbert16.Flags.Intrinsic.TripleFirst
public import Hilbert16.Flags.Intrinsic.ColumnDomain
public import Hilbert16.Flags.Intrinsic.GateAnchors

@[expose] public section

/-! All charts generated before the first scalar solve use
the same ordinary input at every scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {a : α}
  {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ}
local notation "m₀" => T.points 0 (T.zone 0)
attribute [local irreducible] Moving.points sampleBorder

lemma Arrival.diagonal [m.NeBot] (h : Arrival T bg y .empty a id Z k) (i : Fin (n+1)) :
    Z i.val =ᶠ[T.flank i 0] Z (i.val+1) := by
  have he (j : Fin (n+1)) : Profile.empty.regained bg h.target j =ᶠ[m₀] Z 0 := by
    rw [h.bottom]
    filter_upwards [h.offset] with x hx
    have hu := sub_eq_zero.mp (show h.target.ord x-h.pilot x=0 from hx)
    rw [Profile.regained,Profile.proposed,Profile.empty_restore,h.anchor,h.place,hu]
    rfl
  have hs := (T.flank_le i 0).trans (T.zone_le (Fin.zero_le i) 0)
  have hv := ((h.read i).joint (.inl rfl) (.inr rfl)).trans ((he i).filter_mono hs)
  refine EventuallyEq.trans ?_ hv.symm
  by_cases hi : i=0
  · subst i;exact .rfl
  have hu : i.val=(prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    change _ = i.val-1+1;omega
  rw [hu]
  exact ((h.read (prev i)).joint (.inr rfl) (.inr rfl)).trans ((he _).filter_mono hs)

variable [l.NeBot]
local notation "R" => rawTriple L bg y Profile.empty starts id

theorem rawTriple_diagonal : (R).Diagonal := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro k F ⟨φ,hm,hφ,hd,hb⟩ i s _
    have he (j : Fin (n+1)) : F.D.raw bg j=F.base := by
      rw [hb]
      nth_rw 1 [hd]
      funext x
      change L.jointPoint bg _ (_,Profile.empty.restore L bg _ _) = _
      rw [Profile.empty_restore]
      change L.jointPoint bg _ (_,predictFrom k (φ x.1) (φ x.1) x.2)=_
      rw [predictFrom,sub_self,add_zero]
      rfl
    rw [previous,he i,he (prev i),ite_self]
  · rintro d k F h
    obtain ⟨u⟩ := GeneratesRay.arrives h
    exact ⟨h.2.1.1,u.diagonal⟩
  rintro d k F h v
  obtain ⟨u⟩ := GeneratesBatch.arrives h v
  exact u.diagonal

theorem rawTriple_first (M : ℝ) :
    ∀ᶠ t in atTop,((rawTriple L bg y .empty starts (Profile.empty.ordinary L bg)).register t).Fewer (Register.first L M bg y) := by
  rw [Profile.empty_ordinary]
  exact rawTriple_diagonal.first M

end Hilbert16.Flags.RealProfile
