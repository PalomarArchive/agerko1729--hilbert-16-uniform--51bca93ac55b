module

public import Hilbert16.Flags.FamilyOperation
public import Hilbert16.Dynamic.Atom

@[expose] public section

/-! Joint smoothness of ordinary analytic coefficients and signed monomials on dynamic bands. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [IsScalarTower ℝ ℂ Y] {g : Y → ℂ} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

namespace Moving
variable {drift : Option ℝ} (T : L.Moving m A B U p drift) [m.NeBot] {ord : β × ℂ → Y}

theorem joint_atom_motion [Driven drift] (hA : 0 < A) (h : q ≤ n+1) (e : Exponent q)
    (ho : T.OnBand ord K 0) (hg : AnalyticOnNhd ℂ g K) :
    T.JointRows ord (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    constructor
    · apply Joint.row
      filter_upwards [(ho.higher (Fin.zero_le (top h))).mem,(T.character_motion h hA e 0).smooth] with x hx hz
      exact (hz.comp (x.2,ord x) contDiffAt_fst).mul
        (((hg _ hx).restrictScalars (𝕜 := ℝ)).contDiffAt.comp (x.2,ord x) contDiffAt_snd)
    intro t
    rw [Tree.atom_next]
    split
    · exact ih _ _
    exact T.joint_zero _

variable {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}
open scoped Classical

theorem joint_generated_motion [Driven drift] (h : q ≤ n+1) (a : Generators q P I)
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
      have hl : ∀ᶠ x in T.points 0 (T.zone (top h)), ContDiffAt ℝ 1 (fun w => R (x.1,w)) x.2 := by
        filter_upwards [eventually_all.mpr (fun j => (T.character_motion h hA (a.step j) 0).smooth)] with x hx
        exact contDiffAt_pi.mpr hx
      have he (u : P) : ∀ᶠ x in T.points 0 (T.zone (top h)), ContDiffAt ℝ 1
          (fun w : ℂ × Y => χ (.ofAdd (a.shift u)) (x.1,w.1)*H u (w.2,R (x.1,w.1))) (x.2,ord x) := by
        obtain ⟨C,hC⟩ := bounded_compact (fun y hy => ha y hy u) ht.compact ht.mem hr
        filter_upwards [hC,hl,(T.character_motion h hA (a.shift u) 0).smooth] with x hx hr hz
        let t := (x.2,ord x)
        exact (hz.comp t contDiffAt_fst).mul (((hx.2.restrictScalars (𝕜 := ℝ)).contDiffAt.comp t
          (contDiffAt_snd.prodMk (hr.comp t contDiffAt_fst))))
      filter_upwards [eventually_all.mpr he] with x hx
      exact ContDiffAt.sum (fun u _ => hx u)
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
end Hilbert16.Flags.Layout
