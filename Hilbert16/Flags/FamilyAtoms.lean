module

public import Hilbert16.Flags.FamilyOperation
public import Hilbert16.Flags.FeedAtom

@[expose] public section

/-! Ordinary analytic coefficients and positive monomials as families. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [IsScalarTower ℝ ℂ Y] {g : Y → ℂ} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

namespace Moving
variable (T : L.Moving m A B U p) [m.NeBot] {ord : β × ℂ → Y}

theorem joint_atom (h : q ≤ n+1) (e : Exponent q)
    (ho : T.OnBand ord K 0) (hg : AnalyticOnNhd ℂ g K) :
    T.JointRows ord (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    constructor
    · apply Joint.row
      filter_upwards [(ho.higher (Fin.zero_le (top h))).mem,T.character_hol h e 0] with x hx hz
      have ha : AnalyticAt ℂ (T.loose (Tree.atom h e g).root x.1) (x.2,ord x) :=
        (hz.comp_of_eq analyticAt_fst rfl).mul ((hg _ hx).comp_of_eq analyticAt_snd rfl)
      exact ha.restrictScalars.contDiffAt
    intro t
    rw [Tree.atom_next]
    split
    · exact ih _ _
    exact T.joint_zero _

variable {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}
open scoped Classical

theorem joint_generated (h : q ≤ n+1) (a : Generators q P I)
    (hA : 0 < A) (hb : ∀ j, Buffers A (extend h (a.step j)))
    (ho : T.OnBand ord J 0) (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.JointRows ord (Tree.generated h a H) h := by
  induction q generalizing P I with
  | zero => trivial
  | succ q ih =>
    have ht := ho.higher (Fin.zero_le (top h))
    constructor
    · apply Joint.row
      let χ := character (T.stack h)
      let R := a.inputs χ
      have hr : Tendsto R (T.points 0 (T.zone (top h))) (𝓝 0) :=
        tendsto_pi_nhds.mpr fun j => T.character_small h hA (a.pos j) (hb j) 0
      have hl : ∀ᶠ x in T.points 0 (T.zone (top h)), AnalyticAt ℂ (fun w => R (x.1,w)) x.2 := by
        filter_upwards [eventually_all.mpr (fun j => T.character_hol h (a.step j) 0)] with x hx
        exact AnalyticAt.pi hx
      have he (u : P) : ∀ᶠ x in T.points 0 (T.zone (top h)), AnalyticAt ℂ
          (fun w : ℂ × Y => χ (.ofAdd (a.shift u)) (x.1,w.1)*H u (w.2,R (x.1,w.1))) (x.2,ord x) := by
        obtain ⟨C,hC⟩ := bounded_compact (fun y hy => ha y hy u) ht.compact ht.mem hr
        filter_upwards [hC,hl,T.character_hol h (a.shift u) 0] with x hx hr hz
        exact (hz.comp_of_eq analyticAt_fst rfl).mul
          (hx.2.comp_of_eq (analyticAt_snd.prod (hr.comp_of_eq analyticAt_fst rfl)) rfl)
      filter_upwards [eventually_all.mpr he] with x hx
      exact (Finset.analyticAt_fun_sum _ (fun u _ => hx u)).restrictScalars.contDiffAt
    intro t
    rw [Tree.generated,Tree.next]
    split
    · refine ih _ _ ?_ (fun _ hy => a.fn_analytic (ha _ hy) t)
      intro j
      change Buffers A (extend _ (Exponent.tail (a.step j.val)))
      rw [extend_tail h j.2]
      exact hb j.val
    exact T.joint_zero _

end Moving

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma analytic_atom {x : Point n Y} (h : q ≤ n+1) (e : Exponent q) (hg : AnalyticAt ℂ g x.2) :
    AnalyticAt ℂ (Tree.atom h e g).root x := by
  rw [Tree.atom_root]
  refine AnalyticAt.mul ?_ (hg.comp_of_eq analyticAt_snd rfl)
  change AnalyticAt ℂ (fun z : Point n Y => Complex.exp (-∑ i, (ofLex e i:ℂ)*z.1 (down h i))) x
  refine (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_).neg.cexp
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (down h i)).analyticAt _).comp analyticAt_fst

theorem Family.atom {e : Exponent (n+1)} (he : 0 ≤ e) (hg : AnalyticOnNhd ℂ g J) :
    L.Family bg J (Tree.atom le_rfl e g) := by
  refine ⟨certified_atom _ _ hg,Tree.clean_atom _ he _,concentrates_atom _ he (fun y hy => (hg y hy).continuousAt),
    Eventually.of_forall ?_,Eventually.of_forall ?_⟩
  · intro A β m _ B U p T ord K h
    exact T.joint_atom _ _ h.band (hg.mono h.subset)
  intro A β m _ B U p T ord K h
  filter_upwards [(h.band.higher (Fin.zero_le (Fin.last n))).mem] with x hx
  exact analytic_atom _ _ (hg _ (h.subset hx))

end Hilbert16.Flags.Layout

