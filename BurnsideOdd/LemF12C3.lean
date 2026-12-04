import BurnsideOdd.LemF12C2
import BurnsideOdd.LemF12XC
import BurnsideOdd.TieBreak3

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd

namespace LemF12C

variable {α : Type*}

theorem extR {Y : SideSys ℕ α} (hY : Y.Ax) {g g' E : ℕ} (hgg : succOf g Y.labels = some g')
    (hu : 2 * Y.slen g [g'] < 2 * Y.slen g [] + E)
    (hv : 2 * Y.slen g [g] < 2 * Y.slen g [g', g] + E) :
    ∀ γ, Y.Cfg γ → g' ∉ γ →
      (g ∉ γ → 2 * Y.slen g (g' :: γ) < 2 * Y.slen g γ + E) ∧
      (g ∈ γ → 2 * Y.slen g γ < 2 * Y.slen g (g' :: γ) + E) := by
  intro γ hγ hg'γ
  have hnd := hY.nodup
  have lg := succOf_mem_self _ hgg
  have lg' := succOf_mem _ hgg
  have ngg : g ≠ g' := succOf_ne _ hnd hgg
  obtain ⟨Bc, hBc, hBmem⟩ : ∃ Bc : List ℕ, Y.Cfg Bc ∧ ∀ c, c ∈ Bc ↔ (c = g ∧ g ∈ γ) := by
    by_cases h : g ∈ γ
    · exact ⟨[g], ⟨List.nodup_singleton g, by simp [lg]⟩, fun c => by simp [h]⟩
    · exact ⟨[], ⟨List.nodup_nil, by simp⟩, fun c => by simp [h]⟩
  have hγ' : Y.Cfg (g' :: γ) := hγ.cons lg' hg'γ
  have hg'B : g' ∉ Bc := fun h => ngg ((hBmem g').mp h).1.symm
  have hB' : Y.Cfg (g' :: Bc) := hBc.cons lg' hg'B
  have a12 : g ∈ γ ↔ g ∈ Bc := by rw [hBmem]; simp
  have q12 : g' ∈ γ ↔ g' ∈ Bc := ⟨fun h => absurd h hg'γ, fun h => absurd h hg'B⟩
  have key : Y.slen g (g' :: γ) + Y.slen g Bc = Y.slen g γ + Y.slen g (g' :: Bc) := by
    by_cases hp : ∃ p, succOf p Y.labels = some g
    · obtain ⟨p, hpg⟩ := hp
      have npg' : p ≠ g' := LemF12.ne_two hnd hpg hgg
      obtain ⟨z₁, B₁, h₁⟩ := hY.exists_side lg hγ.1
      obtain ⟨z₂, B₂, h₂⟩ := hY.exists_side lg hBc.1
      obtain ⟨z₃, B₃, h₃⟩ := hY.exists_side lg hγ'.1
      obtain ⟨z₄, B₄, h₄⟩ := hY.exists_side lg hB'.1
      have h := hY.additive hpg hgg hγ.1 hBc.1 hγ'.1 hB'.1 hγ.2 hBc.2 hγ'.2 hB'.2 a12
        (by simp [ngg]) (by rw [List.mem_cons, ← a12]; simp [ngg]) (by simp [npg'])
        (by simp [npg']) q12 (by simp) h₁ h₂ h₃ h₄
      rw [SideSys.slen_eq hY lg hγ h₁, SideSys.slen_eq hY lg hBc h₂,
        SideSys.slen_eq hY lg hγ' h₃, SideSys.slen_eq hY lg hB' h₄]
      omega
    · have hp' : ∀ (σ₁ σ₂ : List ℕ) (p : ℕ), succOf p Y.labels = some g → (p ∈ σ₁ ↔ p ∈ σ₂) :=
        fun _ _ p h => absurd ⟨p, h⟩ hp
      have hq : ∀ q, succOf g Y.labels = some q → q = g' := by
        intro q h; rw [hgg] at h; exact (Option.some.inj h).symm
      have e1 : Y.slen g γ = Y.slen g Bc :=
        SideSys.slen_congr hY lg hγ hBc a12 (hp' γ Bc) (fun q h => by rw [hq q h]; exact q12)
      have e2 : Y.slen g (g' :: γ) = Y.slen g (g' :: Bc) :=
        SideSys.slen_congr hY lg hγ' hB' (by simp [ngg, a12]) (hp' _ _)
          (fun q h => by rw [hq q h]; simp)
      omega
  by_cases h : g ∈ γ
  · have e1 : Y.slen g Bc = Y.slen g [g] :=
      SideSys.slen_mem hY lg hBc ⟨List.nodup_singleton g, by simp [lg]⟩ (fun c => by
        rw [hBmem]; simp [h])
    have e2 : Y.slen g (g' :: Bc) = Y.slen g [g', g] :=
      SideSys.slen_mem hY lg hB' ⟨by simp [Ne.symm ngg], by simp [lg, lg']⟩ (fun c => by
        rw [List.mem_cons, hBmem]; simp [h])
    exact ⟨fun h' => absurd h h', fun _ => by omega⟩
  · have e1 : Y.slen g Bc = Y.slen g [] :=
      SideSys.slen_mem hY lg hBc ⟨List.nodup_nil, by simp⟩ (fun c => by rw [hBmem]; simp [h])
    have e2 : Y.slen g (g' :: Bc) = Y.slen g [g'] :=
      SideSys.slen_mem hY lg hB' ⟨List.nodup_singleton g', by simp [lg']⟩ (fun c => by
        rw [List.mem_cons, hBmem]; simp [h])
    exact ⟨fun _ => by omega, fun h' => absurd h' h⟩

theorem extL {Y : SideSys ℕ α} (hY : Y.Ax) {g g' E : ℕ} (hgg : succOf g Y.labels = some g')
    (hu : 2 * Y.slen g' [g] < 2 * Y.slen g' [] + E)
    (hv : 2 * Y.slen g' [g'] < 2 * Y.slen g' [g, g'] + E) :
    ∀ γ, Y.Cfg γ → g ∉ γ →
      (g' ∉ γ → 2 * Y.slen g' (g :: γ) < 2 * Y.slen g' γ + E) ∧
      (g' ∈ γ → 2 * Y.slen g' γ < 2 * Y.slen g' (g :: γ) + E) := by
  intro γ hγ hgγ
  have hnd := hY.nodup
  have lg := succOf_mem_self _ hgg
  have lg' := succOf_mem _ hgg
  have ngg : g ≠ g' := succOf_ne _ hnd hgg
  obtain ⟨Bc, hBc, hBmem⟩ : ∃ Bc : List ℕ, Y.Cfg Bc ∧ ∀ c, c ∈ Bc ↔ (c = g' ∧ g' ∈ γ) := by
    by_cases h : g' ∈ γ
    · exact ⟨[g'], ⟨List.nodup_singleton g', by simp [lg']⟩, fun c => by simp [h]⟩
    · exact ⟨[], ⟨List.nodup_nil, by simp⟩, fun c => by simp [h]⟩
  have hγ' : Y.Cfg (g :: γ) := hγ.cons lg hgγ
  have hgB : g ∉ Bc := fun h => ngg ((hBmem g).mp h).1
  have hB' : Y.Cfg (g :: Bc) := hBc.cons lg hgB
  have aUpper : g' ∈ γ ↔ g' ∈ Bc := by rw [hBmem]; simp
  have pUpper : g ∈ γ ↔ g ∈ Bc := ⟨fun h => absurd h hgγ, fun h => absurd h hgB⟩
  have key : Y.slen g' (g :: γ) + Y.slen g' Bc = Y.slen g' γ + Y.slen g' (g :: Bc) := by
    by_cases hq : ∃ q, succOf g' Y.labels = some q
    · obtain ⟨q, hg'q⟩ := hq
      have ngq : g ≠ q := LemF12.ne_two hnd hgg hg'q
      obtain ⟨z₁, B₁, h₁⟩ := hY.exists_side lg' hγ.1
      obtain ⟨z₂, B₂, h₂⟩ := hY.exists_side lg' hγ'.1
      obtain ⟨z₃, B₃, h₃⟩ := hY.exists_side lg' hBc.1
      obtain ⟨z₄, B₄, h₄⟩ := hY.exists_side lg' hB'.1
      have h := hY.additive hgg hg'q hγ.1 hγ'.1 hBc.1 hB'.1 hγ.2 hγ'.2 hBc.2 hB'.2
        (by simp [Ne.symm ngg]) aUpper (by rw [List.mem_cons, ← aUpper]; simp [Ne.symm ngg]) pUpper
        (by simp) (by simp [Ne.symm ngq]) (by simp [Ne.symm ngq]) h₁ h₂ h₃ h₄
      rw [SideSys.slen_eq hY lg' hγ h₁, SideSys.slen_eq hY lg' hγ' h₂,
        SideSys.slen_eq hY lg' hBc h₃, SideSys.slen_eq hY lg' hB' h₄]
      omega
    · have hq' : ∀ (σ₁ σ₂ : List ℕ) (q : ℕ), succOf g' Y.labels = some q → (q ∈ σ₁ ↔ q ∈ σ₂) :=
        fun _ _ q h => absurd ⟨q, h⟩ hq
      have hp : ∀ p, succOf p Y.labels = some g' → p = g := fun p h => succOf_inj _ hnd h hgg
      have e1 : Y.slen g' γ = Y.slen g' Bc :=
        SideSys.slen_congr hY lg' hγ hBc aUpper (fun p h => by rw [hp p h]; exact pUpper) (hq' γ Bc)
      have e2 : Y.slen g' (g :: γ) = Y.slen g' (g :: Bc) :=
        SideSys.slen_congr hY lg' hγ' hB' (by simp [Ne.symm ngg, aUpper])
          (fun p h => by rw [hp p h]; simp) (hq' _ _)
      omega
  by_cases h : g' ∈ γ
  · have e1 : Y.slen g' Bc = Y.slen g' [g'] :=
      SideSys.slen_mem hY lg' hBc ⟨List.nodup_singleton g', by simp [lg']⟩ (fun c => by
        rw [hBmem]; simp [h])
    have e2 : Y.slen g' (g :: Bc) = Y.slen g' [g, g'] :=
      SideSys.slen_mem hY lg' hB' ⟨by simp [ngg], by simp [lg, lg']⟩ (fun c => by
        rw [List.mem_cons, hBmem]; simp [h])
    exact ⟨fun h' => absurd h h', fun _ => by omega⟩
  · have e1 : Y.slen g' Bc = Y.slen g' [] :=
      SideSys.slen_mem hY lg' hBc ⟨List.nodup_nil, by simp⟩ (fun c => by rw [hBmem]; simp [h])
    have e2 : Y.slen g' (g :: Bc) = Y.slen g' [g] :=
      SideSys.slen_mem hY lg' hB' ⟨List.nodup_singleton g, by simp [lg]⟩ (fun c => by
        rw [List.mem_cons, hBmem]; simp [h])
    exact ⟨fun _ => by omega, fun h' => absurd h' h⟩

end LemF12C

namespace Shifts12

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls

theorem signedAt_proved {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (hk : 1 ≤ k)
    (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) : SignedAt T := by
  intro W Pre Y Post u N g hW hYp hYR hscan H hpre hend og og' hsucc
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hYax : (sysW T W).Ax := H.sysAx hC
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hinv := hC.inv_inv
  have hne := hC.inv_ne
  have eS : (RankR.ctxR T).S = τ := rfl
  have eτ : (RankR.ctxR T).τ = τ := rfl
  obtain ⟨e, he, hfe, hθe⟩ := og.root
  have hred : L515.PwRed (RankR.ctxR T).inv e :=
    L515.PwRed.of_cycRed (RankR.ctxR_root_red T hn1 hk he)
  have hepos : 0 < e.length := (hC.root_primitive e he).length_pos
  have hue : ((RankR.ctxR T).τ + 1) * e.length ≤ u.length := by
    rw [eτ]
    have : (τ + 1) * e.length ≤ (5 * τ + 3) * e.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have rot_e : ∀ c ∈ (RankR.ctxR T).Root, ∀ z, z <:+: u → FracPower c z →
      ((RankR.ctxR T).τ + 1) * e.length ≤ z.length → c ~r e := by
    intro c hc z hz hcz hlen
    have hez : FracPower e z := S47.frac_sub hfe hz
    have hcl : c.length = e.length := hC.root_length_eq he hc hez hcz hlen
    have h1 : e.length ≤ ((RankR.ctxR T).τ + 1) * e.length := Nat.le_mul_of_pos_left _ (by omega)
    exact FinWide.rot_of_same (by rw [hcl]; exact hepos) hcl hcz hez (by rw [hcl]; omega)
  have occU : ∀ c', OccAt (RankR.ctxR T) (5 * τ + 3) W c' u → ∀ P x k' y S b,
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T) c' P x k' y S b →
      x ++ k' ++ y = u := by
    intro c' hc' P x k' y S b ho
    obtain ⟨hP, hl⟩ := TState.ofWord_occ hC H ho
    exact OccAt.unique ⟨P, S, hl, hP⟩ hc'
  have occR : ∀ c', OccAt (RankR.ctxR T) (5 * τ + 3) W c' u → ∀ P x k' y S b,
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T) c' P x k' y S b →
      b ~r e ∧ b.length = e.length ∧ k' <:+: u ∧ ((RankR.ctxR T).τ + 1) * e.length ≤ k'.length := by
    intro c' hc' P x k' y S b ho
    have hw := occU c' hc' P x k' y S b ho
    obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
    have hbu : FracPower b u := by rw [← hw]; exact hfb
    have hrot := rot_e b hb u (List.infix_refl u) hbu hue
    have hbl : b.length = e.length := hrot.perm.length_eq
    refine ⟨hrot, hbl, by rw [← hw]; exact ⟨x, y, rfl⟩, by rw [← hbl]; exact hkb⟩
  have HYf : ∀ b, b ~r e → ∀ c ∈ (RankR.ctxR T).Root, FracPower c u → ∀ w, FracPower b w →
      FracPower (winv (RankR.ctxR T).inv c) w → 2 * w.length < b.length :=
    fun b hb c hc hcu w h1 h2 =>
      LemF12C.opp_half_rot hinv hne hepos hred hb (rot_e c hc u (List.infix_refl u) hcu hue) h1 h2
  have HXf : ∀ c ∈ (RankR.ctxR T).Root, FracPower c u → ∀ d ∈ (RankR.ctxR T).Root, ∀ kk,
      kk <:+: u → ((RankR.ctxR T).τ + 1) * e.length ≤ kk.length → FracPower d kk → ∀ w,
      FracPower (winv (RankR.ctxR T).inv c) w → FracPower d w → 2 * w.length < c.length := by
    intro c hc hcu d hd kk hkk hkl hdk w h1 h2
    have hdrot := rot_e d hd kk hkk hdk hkl
    have hcrot := rot_e c hc u (List.infix_refl u) hcu hue
    have h3 := LemF12C.opp_half_rot hinv hne hepos hred hdrot hcrot h2 h1
    rw [hdrot.perm.length_eq, ← hcrot.perm.length_eq] at h3
    exact h3
  set g' := g + Y.length with hg'
  have lg : g ∈ (sysW T W).labels := OccAt.mem_labels hC H og
  have lg' : g' ∈ (sysW T W).labels := OccAt.mem_labels hC H og'
  obtain ⟨P, x, k', y, S, b, ho⟩ := TState.occ_exists hs lg
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, ho₂⟩ := TState.occ_exists hs lg'
  obtain ⟨hbe, hbl, -, -⟩ := occR g og P x k' y S b ho
  obtain ⟨hbe₂, hbl₂, -, -⟩ := occR g' og' P₂ x₂ k₂ y₂ S₂ b₂ ho₂
  have hw := occU g og P x k' y S b ho
  have hw₂ := occU g' og' P₂ x₂ k₂ y₂ S₂ b₂ ho₂
  have hbb : b₂.length = b.length := by rw [hbl, hbl₂]
  have hbbA : ∀ P₃ x₃ k₃ y₃ S₃ b₃, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ
      (RankR.ctxR T) g' P₃ x₃ k₃ y₃ S₃ b₃ → b₃.length = b.length := by
    intro P₃ x₃ k₃ y₃ S₃ b₃ h3
    rw [(occR g' og' _ _ _ _ _ _ h3).2.1, hbl]
  have hbbA' : ∀ P₃ x₃ k₃ y₃ S₃ b₃, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ
      (RankR.ctxR T) g P₃ x₃ k₃ y₃ S₃ b₃ → b₃.length = b₂.length := by
    intro P₃ x₃ k₃ y₃ S₃ b₃ h3
    rw [(occR g og _ _ _ _ _ _ h3).2.1, hbl₂]
  have HY₁ : ∀ c ∈ (RankR.ctxR T).Root, FracPower c (x₂ ++ k₂ ++ y₂) → ∀ w, FracPower b w →
      FracPower (winv (RankR.ctxR T).inv c) w → 2 * w.length < b.length := by
    intro c hc hcu; rw [hw₂] at hcu; exact HYf b hbe c hc hcu
  have HY₂ : ∀ c ∈ (RankR.ctxR T).Root, FracPower c (x ++ k' ++ y) → ∀ w, FracPower b₂ w →
      FracPower (winv (RankR.ctxR T).inv c) w → 2 * w.length < b₂.length := by
    intro c hc hcu; rw [hw] at hcu; exact HYf b₂ hbe₂ c hc hcu
  have HX₁ : ∀ c ∈ (RankR.ctxR T).Root, FracPower c (x ++ k' ++ y) → ∀ d ∈ (RankR.ctxR T).Root,
      ∀ P₃ x₃ k₃ y₃ S₃ b₃, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T) g'
        P₃ x₃ k₃ y₃ S₃ b₃ → FracPower d k₃ → ∀ w,
      FracPower (winv (RankR.ctxR T).inv c) w → FracPower d w → 2 * w.length < c.length := by
    intro c hc hcu d hd P₃ x₃ k₃ y₃ S₃ b₃ h3 hdk
    obtain ⟨-, -, hku, hkl⟩ := occR g' og' _ _ _ _ _ _ h3
    rw [hw] at hcu
    exact HXf c hc hcu d hd k₃ hku hkl hdk
  have HX₂ : ∀ c ∈ (RankR.ctxR T).Root, FracPower c (x₂ ++ k₂ ++ y₂) →
      ∀ d ∈ (RankR.ctxR T).Root,
      ∀ P₃ x₃ k₃ y₃ S₃ b₃, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T) g
        P₃ x₃ k₃ y₃ S₃ b₃ → FracPower d k₃ → ∀ w,
      FracPower (winv (RankR.ctxR T).inv c) w → FracPower d w → 2 * w.length < c.length := by
    intro c hc hcu d hd P₃ x₃ k₃ y₃ S₃ b₃ h3 hdk
    obtain ⟨-, -, hku, hkl⟩ := occR g og _ _ _ _ _ _ h3
    rw [hw₂] at hcu
    exact HXf c hc hcu d hd k₃ hku hkl hdk
  have hμ₁ : (x ++ k' ++ y).length + (3 * (RankR.ctxR T).S + 2 * (RankR.ctxR T).τ + 2) * b.length
      ≤ (RankR.ctxR T).n * b.length := by
    have h1 := hBd g lg P x k' y S b ho
    have h2 : (3 * (RankR.ctxR T).S + 2 * (RankR.ctxR T).τ + 2) * b.length ≤
        (4 * (RankR.ctxR T).S + 3 * (RankR.ctxR T).τ + 3) * b.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hμ₂ : (x₂ ++ k₂ ++ y₂).length +
      (3 * (RankR.ctxR T).S + 2 * (RankR.ctxR T).τ + 2) * b₂.length
      ≤ (RankR.ctxR T).n * b₂.length := by
    have h1 := hBd g' lg' P₂ x₂ k₂ y₂ S₂ b₂ ho₂
    have h2 : (3 * (RankR.ctxR T).S + 2 * (RankR.ctxR T).τ + 2) * b₂.length ≤
        (4 * (RankR.ctxR T).S + 3 * (RankR.ctxR T).τ + 3) * b₂.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hng : g ≠ g' := succOf_ne _ hnd hsucc
  have c0 : (sysW T W).Cfg ([] : List ℕ) := ⟨List.nodup_nil, by simp⟩
  have c1 : (sysW T W).Cfg [g] := ⟨List.nodup_singleton g, by simp [lg]⟩
  have c2 : (sysW T W).Cfg [g'] := ⟨List.nodup_singleton g', by simp [lg']⟩
  have c12 : (sysW T W).Cfg [g', g] := ⟨by simp [Ne.symm hng], by simp [lg, lg']⟩
  have c21 : (sysW T W).Cfg [g, g'] := ⟨by simp [hng], by simp [lg, lg']⟩
  have rB : (sysW T W).rootOf g = b.length := by
    obtain ⟨z, B, hz⟩ := hYax.exists_side lg List.nodup_nil
    rw [SideSys.root_eq hYax lg c0 hz]
    exact S71c.side_B hC H List.nodup_nil ho hz
  have rB₂ : (sysW T W).rootOf g' = b₂.length := by
    obtain ⟨z, B, hz⟩ := hYax.exists_side lg' List.nodup_nil
    rw [SideSys.root_eq hYax lg' c0 hz]
    exact S71c.side_B hC H List.nodup_nil ho₂ hz
  have kE : ∀ B, (2 * τ + 1) * B = 2 * (τ * B) + B := fun B => by ring
  have bRu : 2 * (sysW T W).slen g [g'] <
      2 * (sysW T W).slen g [] + (2 * τ + 1) * (sysW T W).rootOf g := by
    obtain ⟨z0, B0, h0⟩ := hYax.exists_side lg c0.1
    obtain ⟨z1, B1, h1⟩ := hYax.exists_side lg c2.1
    obtain ⟨-, -, hlt⟩ := TState.side_step_succ_u_hf12 hC H.S_pos H.S_le H.τ_le _ hs hnd hsucc
      ho ho₂ hbb HY₁ h0 h1
    rw [SideSys.slen_eq hYax lg c0 h0, SideSys.slen_eq hYax lg c2 h1, rB, kE, ← eS]
    exact hlt
  have bRv : 2 * (sysW T W).slen g [g] <
      2 * (sysW T W).slen g [g', g] + (2 * τ + 1) * (sysW T W).rootOf g := by
    obtain ⟨z0, B0, h0⟩ := hYax.exists_side lg c1.1
    obtain ⟨z1, B1, h1⟩ := hYax.exists_side lg c12.1
    obtain ⟨-, -, hlt⟩ := TState.side_step_succ_v_hf12 hC H.S_pos H.S_le H.τ_le _ hs hnd hsucc
      ho hμ₁ hbbA HX₁ h0 h1
    rw [SideSys.slen_eq hYax lg c1 h0, SideSys.slen_eq hYax lg c12 h1, rB, kE, ← eS]
    exact hlt
  have bLu : 2 * (sysW T W).slen g' [g] <
      2 * (sysW T W).slen g' [] + (2 * τ + 1) * (sysW T W).rootOf g' := by
    obtain ⟨z0, B0, h0⟩ := hYax.exists_side lg' c0.1
    obtain ⟨z1, B1, h1⟩ := hYax.exists_side lg' c1.1
    obtain ⟨-, -, hlt⟩ := TState.side_step_pred_u_hf12 hC H.S_pos H.S_le H.τ_le _ hs hnd hsucc
      ho₂ ho (by rw [hbb]) HY₂ h0 h1
    rw [SideSys.slen_eq hYax lg' c0 h0, SideSys.slen_eq hYax lg' c1 h1, rB₂, kE, ← eS]
    exact hlt
  have bLv : 2 * (sysW T W).slen g' [g'] <
      2 * (sysW T W).slen g' [g, g'] + (2 * τ + 1) * (sysW T W).rootOf g' := by
    obtain ⟨z0, B0, h0⟩ := hYax.exists_side lg' c2.1
    obtain ⟨z1, B1, h1⟩ := hYax.exists_side lg' c21.1
    obtain ⟨-, -, hlt⟩ := TState.side_step_pred_v_hf12 hC H.S_pos H.S_le H.τ_le _ hs hnd hsucc
      ho₂ hμ₂ hbbA' HX₂ h0 h1
    rw [SideSys.slen_eq hYax lg' c2 h0, SideSys.slen_eq hYax lg' c21 h1, rB₂, kE, ← eS]
    exact hlt
  have eR := LemF12C.extR hYax hsucc bRu bRv
  have eL := LemF12C.extL hYax hsucc bLu bLv
  constructor
  · intro γ hγ hn z z' B B' hz hz'
    have hγ' := hγ.cons lg' hn
    have h := eR γ hγ hn
    rw [SideSys.slen_eq hYax lg hγ hz, SideSys.slen_eq hYax lg hγ' hz',
      SideSys.root_eq hYax lg hγ hz] at h
    exact h
  · intro γ hγ hn z z' B B' hz hz'
    have hγ' := hγ.cons lg hn
    have h := eL γ hγ hn
    rw [SideSys.slen_eq hYax lg' hγ hz, SideSys.slen_eq hYax lg' hγ' hz',
      SideSys.root_eq hYax lg' hγ hz] at h
    exact h

theorem signedAtAll_proved {m n τ : ℕ} (hτ : 2 ≤ τ) (hτn : τ ≤ n) : SignedAtAll m n τ :=
  fun k s => signedAt_proved s.val (by omega) (by omega) hτ hτn

theorem lemmaFAt_proved {m n τ : ℕ} (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n) : LemmaFAt m n τ :=
  LemF12X.lemmaFAt_of_signed hτ hn (signedAtAll_proved hτ (by omega))

theorem lemmaFAt_12_proved {m n : ℕ} (hn : 449 ≤ n) : LemmaFAt m n 12 :=
  lemmaFAt_proved (by norm_num) (by omega)

theorem burnside_infinite_449_of_LF2 {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (HSt : HighStructAt m n 12) (space : R557.Space718 m n 12) : Infinite (Burnside m n) :=
  burnside_infinite_449_of_space_of hm odd hn HSt (lemmaFAt_12_proved hn) space

end Shifts12

end BurnsideOdd
