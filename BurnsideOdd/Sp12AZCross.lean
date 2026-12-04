import BurnsideOdd.Sp12AZFinal
import BurnsideOdd.Sp12XGuards
import BurnsideOdd.Sp12AHSplit
import BurnsideOdd.Sp12AGOneArm

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

section FarCorner

variable {ι α : Type*} [DecidableEq ι]

theorem far_corner {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ+1)
    (hτS : C.τ ≤ 2*C.S+2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {g h f : ι}
    (hg : succOf g s.labels = some h) (hf : succOf h s.labels = some f)
    {u u' : List α} {B B' : ℕ} (s₀ : s.Side C [] h u B) (s₁ : s.Side C [f] h u' B') :
    u'.length < u.length + (C.S + C.τ + 1) * B := by
  have hl : h ∈ s.labels := succOf_mem _ hg
  obtain ⟨P,x,k,y,S,b,ho⟩ := TState.occ_exists hs hl
  have hfh : h ≠ f := succOf_ne _ hnd hf
  have nf : h ∉ [f] := by simp [hfh]
  obtain ⟨P₁,x₁,y₁,S₁,b₁,o₁,e₁,eB₁⟩ :=
    TState.side_occ_data hC hS1 hSle hτS hs List.nodup_nil (List.not_mem_nil) ho s₀
  obtain ⟨P₂,x₂,y₂,S₂,b₂,o₂,e₂,eB₂⟩ :=
    TState.side_occ_data hC hS1 hSle hτS hs (List.nodup_singleton f) nf ho s₁
  obtain ⟨Pa,xa,ya,Sa,ba,oa,-,-,⟨-,ny⟩,hx,-⟩ :=
    TState.occ_run hC hS1 hSle hτS (List.nodup_singleton f) nf s hs ho
  have nopred : ∀ ℓ ∈ [f], predOf h none s.labels ≠ some ℓ := by
    intro ℓ hℓ e
    rw [List.mem_singleton] at hℓ
    subst hℓ
    exact succOf_asymm _ hnd hf (succOf_of_predOf hnd e)
  have xl := hx nopred
  obtain ⟨-,ex,-,ey,-,-⟩ := TState.occ_unique hC oa o₂
  have o₁' : s.Occ C h P₁ x₁ k y₁ S₁ b₁ := o₁
  obtain ⟨-,ex₁,-,ey₁,-,-⟩ := TState.occ_unique hC ho o₁'
  subst e₁ e₂ eB₁
  rw [← ex, ← ey, ← ex₁, ← ey₁]
  simp only [List.length_append]
  have e : (C.S + C.τ + 1) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  omega

end FarCorner

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

def LeftCorners (A : Wd m) (g q : ℕ) : Prop :=
  (∀ u B, ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)).Side [] q u B → u.length < 88 * B) ∧
  (∀ u B, ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)).Side [g] q u B → u.length < 88 * B)

theorem corners_of_left (hn : 449 ≤ n) {A : Wd m} (H : (ctxR T).WordHyp 63 A) {g q : ℕ}
    (hg : succOf g (TState.ofWord (ctxR T) 63 A).labels = some q) (lc : LeftCorners T A g q) :
    Corners ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)) g q 88 25 := by
  have K := ctxR_std T (by decide) (by omega)
  refine ⟨lc.1, lc.2, fun f hf u u' B B' s₀ s₁ => ?_⟩
  exact far_corner K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
    hg hf s₀ s₁

theorem too_short (hn : 449 ≤ n) {A P u S' v : Wd m} {q K : ℕ}
    (og : (ctxR T).LongOcc 63 A P u S') (ov : OccAt (ctxR T) 63 A q v) (lt : P.length < q)
    (sh : S47.Short (ctxR T) 26 (seg A (P.length+u.length) K)) (hend : q+v.length ≤ K)
    (hK : K ≤ A.length) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨f,hf,ff,big⟩ := ov.root
  rw [L718.seg_eq_win] at sh
  have := guard_entry_bound T ax ⟨P,S',og,rfl⟩ ov lt hf ff sh hend hK
  omega

namespace Window

open Sp12C Sp12D Sp12E Sp12P Sp12P.Window

variable {r : ℕ} (d : Sp12P.Window m n r)

theorem k1_le_far
    (vm : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀ ∨
      ∃ W₁ W₂ W₃ W₄, MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄
        d.s₀ d.pp d.qq d.S₀) :
    d.k₁ ≤ d.far := by
  have pq := d.stretch.1.2.2.1
  have key : d.c+(d.k₁-d.pp) < d.ev := by
    simp only [Sp12P.Window.ev, Sp12P.Window.q, Sp12P.Window.c, Sp12P.Window.k₁, WinLow.cut1]
    rcases vm with ⟨-,h⟩|⟨W₁,W₂,W₃,W₄,h,-⟩
    · simp only [cw, clamp, WinLow.cut2, WinLow.cut1] at h
      omega
    · simp only [cw, clamp, mPos, WinLow.cut1] at h
      omega
  simp only [Sp12P.Window.far, Sp12P.Window.ev, Sp12P.Window.b, Sp12P.Window.k₁, WinLow.cut1] at key ⊢
  omega

theorem near_lt_k2
    (vm : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀ ∨
      ∃ W₁ W₂ W₃ W₄ : Wd m, W₁.length ≤ d.mid.length ∧
        MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀) :
    d.near < d.k₂ := by
  have pq := d.stretch.1.2.2.1
  simp only [Sp12P.Window.near, Sp12P.Window.q, Sp12P.Window.c, Sp12P.Window.k₂, WinLow.cut2,
    WinLow.cut1]
  rcases vm with ⟨h,-⟩|⟨W₁,W₂,W₃,W₄,wl,h,-⟩
  · simp only [cw, clamp, WinLow.cut1] at h
    omega
  · simp only [cw, clamp, mPos, WinLow.cut1] at h
    omega

end Window

end BurnsideOdd.Sp12AZ
