module

public import Hilbert16.Transfer.Annulus.Terminal

@[expose] public section

/-! One sectorial row for each endpoint charge. The inverse
position and the scaled logarithm are ordinary inputs. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Site (edge extra extra_nonneg common_le)
variable {L : Law I} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {ε μ : ℝ}

abbrev Args (Y : Type) := Root.Args Y × ℂ × ℂ
def space (G : Grid) := 52+1/G.s
lemma spacious (G : Grid) : 2 ≤ space G := by unfold space; have := G.pos; linarith [one_div_pos.mpr G.pos]
def box (J : Set Y) (G : Grid) := Root.box J ×ˢ Metric.ball (0:ℂ) 2 ×ˢ Metric.ball (0:ℂ) (space G)

def active (L : Law I) (out : Bool) (n : ℕ) (p : Path I) := L.Good p ∧ edge (L.level p) out=n
abbrev Band (L : Law I) (out : Bool) (n : ℕ) := {p // active L out n p}
lemma band {out n} (p : Band L out n) : (L.level p.val).common ≤ n :=
  (common_le out _).trans_eq p.2.2

structure Scene (L : Law I) (J : Set Y) (ε μ : ℝ) where
  B : Budget L ε μ
  openJ : IsOpen J
  d : Y → ℂ
  g : Y → I → ℂ
  dhol : AnalyticOnNhd ℂ d J
  hol : ∀ i,AnalyticOnNhd ℂ (fun y => g y i) J
  ready : ∀ y∈J,B.Ready (g y) (d y)
  room : L.loss+100 ≤ μ

namespace Scene
variable (H : Scene L J ε μ) (out : Bool) (n : ℕ) (p : Path I) (i : Band L out n)
  {v : Args Y} {y : Y}

def site (σ : Bool) (y : Y) (q Q : ℂ) : Site I := ⟨L,q,Q,H.d y,H.g y,σ⟩
def tag (p : Path I) (y : Y) := amp (H.g y) (H.d y) p
def wave (G : Grid) (c : Charge) (out : Bool) (x r : ℂ) :=
  if out then x^(c.low+c.a)*r^(c.high+G.K*c.count)*(r⁻¹)^(c.low+c.a+c.b)
  else x^(2*G.K*c.right-c.b)
def slot (p : Path I) (v : Args Y) :=
  let c := L.level p
  H.tag p v.1.1 * wave L.G c out v.1.2.1 v.1.2.2.1 * v.1.2.2.2^L.degree p *
    v.2.1^(n-c.up+c.down) * v.1.2.1^(n-logs p) * v.2.2^logs p

lemma tag_hol (hy : y ∈ J) : AnalyticAt ℂ (H.tag p) y := by
  induction p with
  | nil => exact analyticAt_const
  | cons j p ih =>
    have hv : AnalyticAt ℂ (fun y => consume (H.g y) (H.d y) j.1) y := by
      cases j.1
      · exact H.hol _ _ hy
      · exact H.dhol _ hy
      exact analyticAt_const
    exact hv.mul ih

lemma slot_hol (hv : v∈box J L.G) : AnalyticAt ℂ (H.slot out n p) v := by
  let c := L.level p
  have ha := (H.tag_hol p hv.1.1).comp_of_eq (analyticAt_fst.comp (analyticAt_fst (p:=v))) rfl
  have hx : AnalyticAt ℂ (fun v : Args Y => v.1.2.1) v := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hw : AnalyticAt ℂ (fun v : Args Y => v.1.2.2) v := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hr := analyticAt_fst.comp hw
  have hn : v.1.2.2.1 ≠ 0 := norm_pos_iff.mp (by linarith [hv.1.2.2.1])
  have h : AnalyticAt ℂ (fun v : Args Y => wave L.G c out v.1.2.1 v.1.2.2.1) v := by
    cases out
    · exact hx.pow _
    exact ((hx.pow _).mul (hr.pow _)).mul ((hr.inv hn).pow _)
  exact (((((ha.mul h).mul ((analyticAt_snd.comp hw).pow _)).mul
    ((analyticAt_fst.comp analyticAt_snd).pow _)).mul (hx.pow _)).mul ((analyticAt_snd.comp analyticAt_snd).pow _))

end Scene
end Hilbert16.Transfer.Sector.Annulus
