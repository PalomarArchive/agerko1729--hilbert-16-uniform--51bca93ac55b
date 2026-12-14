module

public import Hilbert16.Flags.TravelEnd

@[expose] public section

/-! Finite supports for leading exponents on receding tests. -/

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


variable {T W X}
variable (hm : Reads X R w (.step V S H))

theorem Reads.error (hm : Reads X R w (.step V S H)) (ho : ∀ t ∉ S.set,H t = 0) (t : ℝ) :
    Collars.errorAt (W i) (raw R w) (Moving.child R w) (Tree.budget S t) =
      Collars.errorAt (W i) (V ∘ X (q+1)) (fun s => (H s).root ∘ X q) (S.cut (t+1)) := by
  unfold Collars.errorAt
  simp only [hm.root,Tree.root,hm.child]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_insert _ _) fun u hu hn => ?_
  have hu : u = t := (Finset.mem_insert.mp hu).resolve_right hn
  subst u
  have he : t ∉ S.set := fun hh => hn (Support.mem_cut.mpr ⟨hh,(lt_add_one _).le⟩)
  rw [ho t he]
  change weight (W i) (-t) * ((0 : Tree n Y q).root ∘ X q) = 0
  ext; simp

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot]
  (hl : Tree.Legal J (.step V S H)) (hf : T.Travel W X (.step V S H) hq)
  (hk : K ⊆ J) (ho : T.Endpoints X K)

include hm hl hf hk ho
theorem Reads.growth (s : ℝ) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] 0,Subexponential (T.points k (T.collar (top hq) ε)) (T.V (top hq)) (Moving.child R w s) := by
  by_cases hi : top hq = 0
  · have ht : q = 0 := congrArg Fin.val hi
    subst q
    filter_upwards [(hm.next s).bounded (hl.2 s) hk ho] with ε hh c hc
    obtain ⟨C,hC⟩ := hh
    refine ⟨C,?_⟩
    filter_upwards [hC.filter_mono (T.later (Nat.zero_le k)),T.collar_size 0 k ε] with x hx hv
    change ‖_‖ ≤ Real.exp (C - -c * T.V 0 x)
    exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv.1]))
  rw [hm.child s]
  exact (Travel.incoming (hf.2.1 s) hi).growth k

theorem Reads.cut (hs : T.Similar W) (hz : ∀ s < t, (H s).Null J) :
    T.Cut W R (top hq) w t (Tree.budget S t) := by
  refine ⟨Finset.mem_insert_self _ _,?_,?_,?_,?_⟩
  · intro k
    refine (hs.later _ k).picks ?_ (fun b _ => hm.growth hl hf hk ho b k) (lt_add_one t)
    rw [hm.error hl.1 t]
    obtain ⟨C,hC⟩ := hf.2.2 (t+1)
    filter_upwards [hC] with ε he
    exact ⟨C,T.later (Nat.zero_le k) he⟩
  · intro hi s _
    rw [hm.child]
    exact ⟨Eventually.of_forall fun x => hm.valid x [s],Travel.incoming (hf.2.1 s) hi⟩
  · exact fun _ s _ ht => (hm.next s).zero (hz _ ht)
  intro hi s _ ht
  have hu : q = 0 := congrArg Fin.val hi
  subst q
  exact (hm.next s).terminal_zero hk ho (hz _ ht [])


end Hilbert16.Flags.Layout.Moving
