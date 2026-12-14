module

public import Hilbert16.Flags.Traversal
public import Hilbert16.Flags.Discarded

@[expose] public section

/-! A bounded phase correction at a moving side suffices on
all small fixed collars and preserves infinite-order errors. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}


def SidePhase := ∀ i,Expansion.Bounded (T.flank i 0) (T.Z i-W i)

lemma narrow_flank [m.NeBot] (i k) : T.narrow i k ≤ T.flank i k := by
  rintro s ⟨δ,hd,hs⟩
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in T.points k (T.collar i ε),x ∈ s
  filter_upwards [TestPath.small_parameters (half_pos hd),tiny] with ε he hh
  filter_upwards [T.here _ _,hs.filter_mono (T.collar_zone i k hh)] with x hx hs
  exact hs (hx.1.2.2.2.trans_lt (by linarith [he.2]))

variable {T W}

lemma SidePhase.delay (h : T.SidePhase W) (k : ℕ) : (T.delay k).SidePhase W := by
  intro i
  rw [T.delay_flank,add_zero]
  obtain ⟨C,hC⟩ := h i
  exact ⟨C,hC.filter_mono (T.flank_later _ (Nat.zero_le k))⟩

variable [m.NeBot]

lemma SidePhase.similar (h : T.SidePhase W) : T.Similar W := by
  intro i
  apply Collars.comparable_of_bounded
  obtain ⟨C,hC⟩ := h i
  filter_upwards [hC.filter_mono (T.narrow_flank i 0)] with ε he
  exact ⟨C,he⟩

omit [m.NeBot] in
lemma SidePhase.large (h : T.SidePhase W) (i k) : Tendsto (fun x => (W i x).re) (T.flank i k) atTop := by
  obtain ⟨C,hC⟩ := h i
  refine tendsto_atTop.mpr fun t => ?_
  filter_upwards [hC.filter_mono (T.flank_later i (Nat.zero_le k)),
    ((T.re_large i k).mono_left (T.flank_le i k)).eventually_ge_atTop (t+C)] with x hx ht
  have hu := (Complex.abs_re_le_norm _).trans hx
  change |T.re i x-(W i x).re| ≤ C at hu
  linarith [(abs_le.mp hu).2]

omit [m.NeBot] in
lemma SidePhase.transfer (h : T.SidePhase W) (he : Expansion.Estimate (T.flank i k) (T.re i) F t) :
    Expansion.Estimate (T.flank i k) (fun x => (W i x).re) F t := by
  obtain ⟨C,hC⟩ := h i
  obtain ⟨K,hK⟩ := he
  refine ⟨K+|t| * C,?_⟩
  filter_upwards [hC.filter_mono (T.flank_later i (Nat.zero_le k)),hK] with x hx ht
  have hu := (Complex.abs_re_le_norm _).trans hx
  change |T.re i x-(W i x).re| ≤ C at hu
  have hh := mul_le_mul_of_nonneg_left hu (abs_nonneg t)
  rw [← abs_mul] at hh
  exact ht.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh).1]))

theorem SidePhase.damped (h : T.SidePhase W) (hg : Decays (T.flank i k) (T.V i) F) (s r : ℝ) :
    Expansion.Estimate (T.flank i k) (fun x => (W i x).re) (weight (W i) (-s)*F) r := by
  have hf := h.transfer (T.flank_decay hg (r-s))
  have hu : Expansion.Estimate (T.flank i k) (fun x => (W i x).re) (weight (W i) (-s)) s :=
    weight_bound (.of_forall fun _ => le_rfl)
  simpa only [add_sub_cancel] using hu.mul hf

end Hilbert16.Flags.Layout.Moving
