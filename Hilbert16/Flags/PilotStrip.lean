module

public import Hilbert16.Flags.SlowLine
public import Hilbert16.Flags.StageSample

@[expose] public section

/-! Independent pilots over the entire forward range. All strip
points are receding samples because the least speed grows. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

lemma zero_rate_eq (L : Layout f l n) (a : α) (b c : Fin (n+1) → ℂ → ℂ) : L.rate a b 0 = L.rate a c 0 := by
  have he : L.realPath a b 0 = L.realPath a c 0 := funext fun t => congrArg re (L.free_path_independent _ _ _ _ L.zero_free)
  unfold rate;rw [he]

structure Pilot (L : Layout f l n) (m : Filter β) (B : ℝ) (y : ι→ℝ) where
  a : β → α
  far : Tendsto a m l
  φ : β → ℂ → ι → ℂ
  forward : ForwardArc m B y φ

namespace Pilot
variable (P : L.Pilot m B y) (W : ℝ)

def strip (x : β) := {z : ℂ | -B ≤ z.re ∧ |z.im| * L.rate (P.a x) (fun _ _ => 0) 0 z.re ≤ W}
def points := comap Prod.fst m ⊓ 𝓟 {x : β × ℂ | x.2 ∈ P.strip W x.1}

lemma base : Tendsto Prod.fst (P.points W) m := tendsto_comap.mono_left inf_le_left
lemma here : ∀ᶠ p in P.points W,p.2 ∈ P.strip W p.1 := le_principal_iff.mp inf_le_right

lemma every {q : β × ℂ → Prop} : (∀ᶠ p in P.points W,q p) ↔ ∀ᶠ x in m,∀ z ∈ P.strip W x,q (x,z) := by
  rw [points,eventually_inf_principal,eventually_comap]
  exact ⟨fun h => h.mono fun x hx t ht => hx (x,t) rfl ht,fun h => h.mono fun x hx p hp ht => by
    rcases p with ⟨y,t⟩;cases hp;exact hx t ht⟩

lemma lower : ∀ᶠ x in P.points W,-B ≤ x.2.re := (P.here W).mono fun _ h => h.1

def sweep := (P.forward.reindex (P.base W)).centers L (P.far.comp (P.base W)) (P.lower W)
def center := P.forward.centers L P.far (u:=fun _ => -B) (.of_forall fun _ => le_rfl)

lemma equipped : (P.sweep W).Data (P.φ ∘ Prod.fst) ∧ (P.sweep W).Around (P.φ ∘ Prod.fst) :=
  (P.forward.reindex (P.base W)).equipped _ _ _

lemma target : (P.sweep W).atHeight (im ∘ Prod.snd) = Prod.snd := funext fun x => point_re_im x.2

lemma speed [l.NeBot] : Tendsto (fun x : β × ℂ => L.rate (P.a x.1) (fun _ _ => 0) 0 x.2.re) (P.points W) atTop := by
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  refine tendsto_atTop.mpr fun C => ?_
  have ha := L.packets_iff.mp (((L.forward_smooth B 0).D_grows 0).eventually_ge_atTop C)
  filter_upwards [(P.far.comp (P.base W)).eventually ha,P.lower W] with x ha hx
  exact ha _ h₀ _ hx

theorem height [l.NeBot] : Tendsto (im ∘ (Prod.snd : β × ℂ → ℂ)) (P.points W) (𝓝 0) := by
  have hg := P.speed W
  have hh := hg.const_div_atTop W
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [P.here W,hg.eventually_gt_atTop 0] with x hx hg
  exact (le_div_iff₀ hg).mpr hx.2

lemma window [l.NeBot] : ∀ᶠ x in P.points W,x.2 ∈ Flags.window B := by
  filter_upwards [(P.height W).abs.eventually_lt_const (by simp : |(0:ℝ)| < 1),P.lower W] with x h hh
  exact ⟨by linarith,h⟩

variable (bg : Fin (n+1) → (ι→ℂ) → ℂ) (w : ι → ℝ) (F : Tree n (ι→ℂ) (n+1)) (d : ℕ) (ε : ℝ) (u : ℕ)

def input := P.center.joined bg w P.φ F (d+2) ε u
def background (x : β) (i : Fin (n+1)) := bg i ∘ P.input bg w F d ε u x
def stages := (P.sweep W).scene bg (P.input bg w F d ε u ∘ Prod.fst) (im ∘ Prod.snd)
def draft := P.center.provision bg w F.root P.φ (d+2)
def original := (P.sweep W).scene bg (P.draft bg w F d ∘ Prod.fst) (im ∘ Prod.snd)

lemma stage_place : (P.stages W bg w F d ε u).place = Prod.snd := P.target W
lemma original_place : (P.original W bg w F d).place = Prod.snd := P.target W
lemma stage_background : (P.stages W bg w F d ε u).background = P.background bg w F d ε u ∘ Prod.fst := rfl
lemma stage_input : (P.sweep W).joined bg w (P.φ ∘ Prod.fst) F (d+2) ε u = P.input bg w F d ε u ∘ Prod.fst := rfl

end Pilot
end Hilbert16.Flags.Layout

