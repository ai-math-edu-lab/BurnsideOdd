import BurnsideOdd.LemF12
import BurnsideOdd.Shifts12Z
import BurnsideOdd.ToggleD
import BurnsideOdd.TieBreak2
import BurnsideOdd.Prop520Word
import BurnsideOdd.Cnt4B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd.Shifts12

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls

section LF

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

noncomputable def sysW (W : Wd m) : SideSys ℕ (Fin m × Bool) :=
  (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).sys (RankR.ctxR T)

def SignedPair (W : Wd m) (g g' : ℕ) : Prop :=
  (∀ γ, (sysW T W).Cfg γ → g' ∉ γ → ∀ (z z' : Wd m) (B B' : ℕ),
      (sysW T W).Side γ g z B → (sysW T W).Side (g' :: γ) g z' B' →
      (g ∉ γ → 2 * z'.length < 2 * z.length + (2 * τ + 1) * B) ∧
      (g ∈ γ → 2 * z.length < 2 * z'.length + (2 * τ + 1) * B)) ∧
  (∀ γ, (sysW T W).Cfg γ → g ∉ γ → ∀ (z z' : Wd m) (B B' : ℕ),
      (sysW T W).Side γ g' z B → (sysW T W).Side (g :: γ) g' z' B' →
      (g' ∉ γ → 2 * z'.length < 2 * z.length + (2 * τ + 1) * B) ∧
      (g' ∈ γ → 2 * z.length < 2 * z'.length + (2 * τ + 1) * B))

def SignedAt : Prop :=
  ∀ (W Pre Y Post u : Wd m) (N g : ℕ),
    W = Pre ++ GapMid.pw Y N ++ Post → Primitive Y → Y ∉ (RankR.ctxR T).Root →
    W ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) →
    (RankR.ctxR T).WordHyp (5 * τ + 3) W →
    Pre.length < g → g + Y.length + u.length < Pre.length + N * Y.length →
    OccAt (RankR.ctxR T) (5 * τ + 3) W g u → OccAt (RankR.ctxR T) (5 * τ + 3) W (g + Y.length) u →
    succOf g (sysW T W).labels = some (g + Y.length) →
    SignedPair T W g (g + Y.length)

def LeftTermAt : Prop :=
  ∀ (W Pre Y Post u a : Wd m) (N p r : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ GapMid.pw Y N ++ Post → Primitive Y → Y ∉ (RankR.ctxR T).Root →
    W ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) →
    (RankR.ctxR T).WordHyp (5 * τ + 3) W →
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
      kind seq σ →
    Pre.length < p → p ≤ Pre.length + Y.length →
    p + 3 * Y.length + u.length < Pre.length + N * Y.length →
    (∀ s, s ≤ 3 → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u) →
    u.length < 2 * Y.length →
    r + 4 < seq.length → pt seq (r + 1) = p → pt seq (r + 2) = p + Y.length →
    pt seq (r + 3) = p + 2 * Y.length → pt seq (r + 4) = p + 3 * Y.length →
    pt seq r ≤ Pre.length → RankR.mSeq (r + 2) = RankR.mSeq (r + 3) → r % 2 = 1 →
    a ∈ (RankR.ctxR T).Root → FracPower a u →
    Pre.length + (Y.length - u.length) + (4 * τ + 1) * a.length ≤ p →
    p ∈ σ → p + Y.length ∈ σ → p + 2 * Y.length ∈ σ →
    ∀ (z : Wd m) (B : ℕ), (sysW T W).Side σ p z B →
      ∃ s : Bool, ∀ (z' : Wd m) (B' : ℕ),
        (sysW T W).Side (if s then [p, p + Y.length, p + 2 * Y.length]
          else [p + Y.length, p + 2 * Y.length]) (p + Y.length) z' B' → z.length = z'.length

theorem sgnPair_of {W : Wd m} {g g' A : ℕ} (hY : (sysW T W).Ax) (hg : g ∈ (sysW T W).labels)
    (hg' : g' ∈ (sysW T W).labels) (rg : (sysW T W).rootOf g = A)
    (rg' : (sysW T W).rootOf g' = A) (h : SignedPair T W g g') :
    LemF12.SgnPair (sysW T W) g g' ((2 * τ + 1) * A) := by
  constructor
  · intro γ hγ hn
    have hγ' := hγ.cons hg' hn
    obtain ⟨z, B, hz⟩ := hY.exists_side hg hγ.1
    obtain ⟨z', B', hz'⟩ := hY.exists_side hg hγ'.1
    have h1 := h.1 γ hγ hn z z' B B' hz hz'
    rw [SideSys.slen_eq hY hg hγ hz, SideSys.slen_eq hY hg hγ' hz', ← rg,
      SideSys.root_eq hY hg hγ hz]
    exact h1
  · intro γ hγ hn
    have hγ' := hγ.cons hg hn
    obtain ⟨z, B, hz⟩ := hY.exists_side hg' hγ.1
    obtain ⟨z', B', hz'⟩ := hY.exists_side hg' hγ'.1
    have h1 := h.2 γ hγ hn z z' B B' hz hz'
    rw [SideSys.slen_eq hY hg' hγ hz, SideSys.slen_eq hY hg' hγ' hz', ← rg',
      SideSys.root_eq hY hg' hγ hz]
    exact h1

theorem lemmaF_of (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 17 ≤ n)
    (HS : SignedAt T) (HL : LeftTermAt T) : LemmaF T := by
  intro W Pre Y Post u a N p r kind seq σ hW hYp hYR hscan H hc hp hpv hend hocc hu2 hr e1 e2 e3
    e4 hpre hm23 hodd ha hfa
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hYax : (sysW T W).Ax := H.sysAx hC
  have hQ : (sysW T W).Quant n (τ + τ + 1) (2 * τ) := H.sysQuant hC
  have hcs : (sysW T W).Cand (RankR.thr n τ) RankR.mSeq kind seq σ := TState.cand_sys_iff.mp hc
  have hs := TState.ofWord_invG hC H
  have o0 : OccAt (RankR.ctxR T) (5 * τ + 3) W p u := by simpa using hocc 0 (by norm_num)
  have o1 : OccAt (RankR.ctxR T) (5 * τ + 3) W (p + Y.length) u := by
    simpa using hocc 1 (by norm_num)
  have o2 : OccAt (RankR.ctxR T) (5 * τ + 3) W (p + 2 * Y.length) u := hocc 2 (by norm_num)
  have o3 : OccAt (RankR.ctxR T) (5 * τ + 3) W (p + 3 * Y.length) u := hocc 3 (by norm_num)
  have g0 : seq[r + 1]? = some p := by rw [← e1]; exact get_pt (by omega)
  have g1 : seq[r + 2]? = some (p + Y.length) := by rw [← e2]; exact get_pt (by omega)
  have g2 : seq[r + 3]? = some (p + 2 * Y.length) := by rw [← e3]; exact get_pt (by omega)
  have g3 : seq[r + 4]? = some (p + 3 * Y.length) := by rw [← e4]; exact get_pt (by omega)
  have sw0 : succOf (pt seq r) (sysW T W).labels = some p := by
    rw [← e1]; exact succ_cand hC H hc (j := r) (by omega)
  have s01 : succOf p (sysW T W).labels = some (p + Y.length) := by
    rw [← e2, ← e1]; exact succ_cand hC H hc (j := r + 1) (by omega)
  have s12 : succOf (p + Y.length) (sysW T W).labels = some (p + 2 * Y.length) := by
    rw [← e3, ← e2]; exact succ_cand hC H hc (j := r + 2) (by omega)
  have s23 : succOf (p + 2 * Y.length) (sysW T W).labels = some (p + 3 * Y.length) := by
    rw [← e4, ← e3]; exact succ_cand hC H hc (j := r + 3) (by omega)
  have occLen : ∀ g, OccAt (RankR.ctxR T) (5 * τ + 3) W g u → ∀ P x k' y S b,
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T) g P x k' y S b →
      b.length = a.length := by
    intro g hg P x k' y S b ho
    obtain ⟨hP, hl⟩ := TState.ofWord_occ hC H ho
    have hg' : OccAt (RankR.ctxR T) (5 * τ + 3) W g (x ++ k' ++ y) := ⟨P, S, hl, hP⟩
    have hu := OccAt.unique hg' hg
    obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
    have hlen : ((RankR.ctxR T).τ + 1) * b.length ≤ u.length := by
      rw [← hu]; simp only [List.length_append]; omega
    exact (hC.root_length_eq hb ha (by rw [← hu]; exact hfb) hfa hlen).symm
  have occEx : ∀ g, OccAt (RankR.ctxR T) (5 * τ + 3) W g u → ∃ P x k' y S b,
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T) g P x k' y S b :=
    fun g hg => TState.occ_exists hs (OccAt.mem_labels hC H hg)
  have lbl : ∀ g, OccAt (RankR.ctxR T) (5 * τ + 3) W g u → g ∈ (sysW T W).labels :=
    fun g hg => OccAt.mem_labels hC H hg
  have cnil : (sysW T W).Cfg ([] : List ℕ) := ⟨List.nodup_nil, by simp⟩
  have rootB : ∀ g, OccAt (RankR.ctxR T) (5 * τ + 3) W g u → (sysW T W).rootOf g = a.length := by
    intro g hg
    obtain ⟨z, B, hz⟩ := hYax.exists_side (lbl g hg) List.nodup_nil
    rw [SideSys.root_eq hYax (lbl g hg) cnil hz]
    obtain ⟨P, x, k', y, S, b, ho⟩ := occEx g hg
    rw [side_B hC H List.nodup_nil ho hz]
    exact occLen g hg P x k' y S b ho
  have baseU : ∀ g, OccAt (RankR.ctxR T) (5 * τ + 3) W g u → (sysW T W).slen g [] = u.length := by
    intro g hg
    obtain ⟨z, B, hz⟩ := hYax.exists_side (lbl g hg) List.nodup_nil
    rw [SideSys.slen_eq hYax (lbl g hg) cnil hz]
    obtain ⟨P, S, hl, hP⟩ := hg
    rw [← hP] at hz
    rw [RankCtx.side_nil_eq hC H hl hz]
  have hU : 2 * u.length ≤ (n + 6 * τ + 2) * a.length := by
    obtain ⟨P, S, hl, -⟩ := o0
    have hsub : u <:+: W := ⟨P, S, hl.1.symm⟩
    have hb := hscan.2 a ha u hsub hfa
    have h2 : ((2 * u.length : ℕ) : ℚ) ≤ (((n + 6 * τ + 2) * a.length : ℕ) : ℚ) := by
      push_cast
      nlinarith [hb]
    exact_mod_cast h2
  have gen : ∀ γ, (sysW T W).Cfg γ →
      (sysW T W).slen p (toggle (pt seq r) γ) < (sysW T W).slen p γ + (2 * τ + 1) * a.length := by
    intro γ hγ
    have hγ' := hγ.tog (succOf_mem_self _ sw0)
    obtain ⟨z, B, hz⟩ := hYax.exists_side (lbl p o0) hγ.1
    obtain ⟨z', B', hz'⟩ := hYax.exists_side (lbl p o0) hγ'.1
    rw [SideSys.slen_eq hYax (lbl p o0) hγ hz, SideSys.slen_eq hYax (lbl p o0) hγ' hz']
    obtain ⟨P, x, k', y, S, b, ho⟩ := occEx p o0
    have h := (side_toggle_pred hC H sw0 s01 hγ.1 hγ.2 ho hz hz').1
    rw [occLen p o0 P x k' y S b ho, RankR.ctxR_S, RankR.ctxR_τ] at h
    have e : τ * a.length + (τ + 1) * a.length = (2 * τ + 1) * a.length := by ring
    omega
  have eq1 : ∀ γ, (sysW T W).Cfg γ →
      (sysW T W).slen (p + Y.length) (toggle p γ) <
        (sysW T W).slen (p + Y.length) γ + (τ + 1) * a.length := by
    intro γ hγ
    have hγ' := hγ.tog (lbl p o0)
    obtain ⟨z, B, hz⟩ := hYax.exists_side (lbl _ o1) hγ.1
    obtain ⟨z', B', hz'⟩ := hYax.exists_side (lbl _ o1) hγ'.1
    rw [SideSys.slen_eq hYax (lbl _ o1) hγ hz, SideSys.slen_eq hYax (lbl _ o1) hγ' hz']
    obtain ⟨P, x, k', y, S, b, ho⟩ := occEx _ o1
    have h := (side_toggle_pred_eq hC H s01 s12 hγ.1 hγ.2 ho hz hz'
      (fun P₂ x₂ k₂ y₂ S₂ b₂ ho₂ => by
        rw [occLen p o0 P₂ x₂ k₂ y₂ S₂ b₂ ho₂, occLen _ o1 P x k' y S b ho])).1
    rw [occLen _ o1 P x k' y S b ho, RankR.ctxR_S] at h
    have e : τ * a.length + a.length = (τ + 1) * a.length := by ring
    omega
  have pin1 : Pre.length < p + Y.length := by omega
  have pin2 : Pre.length < p + 2 * Y.length := by omega
  have k12 : p + Y.length + Y.length = p + 2 * Y.length := by ring
  have k23 : p + 2 * Y.length + Y.length = p + 3 * Y.length := by ring
  have sg01 := sgnPair_of T hYax (lbl p o0) (lbl _ o1) (rootB p o0) (rootB _ o1)
    (HS W Pre Y Post u N p hW hYp hYR hscan H hp (by omega) o0 o1 s01)
  have sg12 : LemF12.SgnPair (sysW T W) (p + Y.length) (p + 2 * Y.length)
      ((2 * τ + 1) * a.length) := by
    have h := HS W Pre Y Post u N (p + Y.length) hW hYp hYR hscan H pin1 (by omega) o1
      (by rw [k12]; exact o2) (by rw [k12]; exact s12)
    rw [k12] at h
    exact sgnPair_of T hYax (lbl _ o1) (lbl _ o2) (rootB _ o1) (rootB _ o2) h
  have sg23 : LemF12.SgnPair (sysW T W) (p + 2 * Y.length) (p + 3 * Y.length)
      ((2 * τ + 1) * a.length) := by
    have h := HS W Pre Y Post u N (p + 2 * Y.length) hW hYp hYR hscan H pin2 (by omega) o2
      (by rw [k23]; exact o3) (by rw [k23]; exact s23)
    rw [k23] at h
    have r3 : (sysW T W).rootOf (p + 3 * Y.length) = a.length := rootB _ o3
    exact sgnPair_of T hYax (lbl _ o2) (lbl _ o3) (rootB _ o2) r3 h
  have hmm : ∀ i, RankR.mSeq i = 1 ∨ RankR.mSeq i = 2 := fun i => BurnsideOdd.m_mem i
  have th1 : RankR.thr n τ 1 = 2 * n - (22 * τ + 10) := by simp [RankR.thr]
  have th2 : RankR.thr n τ 2 = n + 10 * τ + 4 := by simp [RankR.thr]
  have hne : RankR.mSeq (r + 1) ≠ RankR.mSeq (r + 2) := by
    intro e
    exact Cnt4.mSeq_no_three (r + 1) ⟨e, hm23⟩
  have hlab : (RankR.thr n τ (RankR.mSeq (r + 1)) = 2 * n - (22 * τ + 10) ∧
        RankR.thr n τ (RankR.mSeq (r + 2)) = n + 10 * τ + 4) ∨
      (RankR.thr n τ (RankR.mSeq (r + 1)) = n + 10 * τ + 4 ∧
        RankR.thr n τ (RankR.mSeq (r + 2)) = 2 * n - (22 * τ + 10)) := by
    rcases hmm (r + 1) with h1 | h1 <;> rcases hmm (r + 2) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨by rw [h1, th1], by rw [h2, th2]⟩
    · exact Or.inr ⟨by rw [h1, th2], by rw [h2, th1]⟩
    · exact absurd (h1.trans h2.symm) hne
  have hlab3 : RankR.thr n τ (RankR.mSeq (r + 3)) = 2 * n - (22 * τ + 10) ∨
      RankR.thr n τ (RankR.mSeq (r + 3)) = n + 10 * τ + 4 := by
    rcases hmm (r + 3) with h | h
    · exact Or.inl (by rw [h, th1])
    · exact Or.inr (by rw [h, th2])
  obtain ⟨m0, m1, m2, hUU, hne0, hne1⟩ := LemF12.core hYax hcs hr g0 g1 g2 g3 sw0 s01 s12 s23
    hn hlab hlab3 (rootB p o0) (rootB _ o1) (rootB _ o2) hU (baseU p o0) (baseU _ o1)
    (baseU _ o2) gen eq1 sg01 sg12 sg23 hQ
  refine ⟨hUU, ?_⟩
  by_contra hcon
  have hvis : Pre.length + (Y.length - u.length) + (4 * τ + 1) * a.length ≤ p := by omega
  have hσ : (sysW T W).Cfg σ := by
    refine ⟨hcs.common.nodup, fun c hc' => ?_⟩
    obtain ⟨l₁, l₂, e⟩ := hcs.common.consecutive
    rw [← e]
    exact List.mem_append_left _ (List.mem_append_right _ (hcs.common.sub c hc'))
  obtain ⟨z, B, hz⟩ := hYax.exists_side (lbl p o0) hσ.1
  obtain ⟨s, hs'⟩ := HL W Pre Y Post u a N p r kind seq σ hW hYp hYR hscan H hc hp hpv hend hocc
    hu2 hr e1 e2 e3 e4 hpre hm23 hodd ha hfa hvis m0 m1 m2 z B hz
  have l1 := lbl _ o1
  have n01 : p ≠ p + Y.length := succOf_ne _ hYax.nodup s01
  have n02 : p ≠ p + 2 * Y.length := LemF12.ne_two hYax.nodup s01 s12
  have n12 : p + Y.length ≠ p + 2 * Y.length := succOf_ne _ hYax.nodup s12
  cases s
  · have hc1 : (sysW T W).Cfg [p + Y.length, p + 2 * Y.length] := by
      refine ⟨List.nodup_cons.mpr ⟨fun h => n12 (List.mem_singleton.mp h), List.nodup_singleton _⟩,
        fun c hc' => ?_⟩
      rcases List.mem_cons.mp hc' with h | hc'
      · rw [h]; exact l1
      · rw [List.mem_singleton.mp hc']; exact lbl _ o2
    obtain ⟨z', B', hz'⟩ := hYax.exists_side l1 hc1.1
    have e := hs' z' B' (by simpa using hz')
    apply hne0
    rw [SideSys.slen_eq hYax (lbl p o0) hσ hz, SideSys.slen_eq hYax l1 hc1 hz', e]
  · have hc1 : (sysW T W).Cfg [p, p + Y.length, p + 2 * Y.length] := by
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr
        ⟨fun h => n12 (List.mem_singleton.mp h), List.nodup_singleton _⟩⟩, fun c hc' => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · exact n01 h
        · exact n02 (List.mem_singleton.mp h)
      · rcases List.mem_cons.mp hc' with h | hc'
        · rw [h]; exact lbl p o0
        · rcases List.mem_cons.mp hc' with h | hc'
          · rw [h]; exact l1
          · rw [List.mem_singleton.mp hc']; exact lbl _ o2
    obtain ⟨z', B', hz'⟩ := hYax.exists_side l1 hc1.1
    have e := hs' z' B' (by simpa using hz')
    apply hne1
    rw [SideSys.slen_eq hYax (lbl p o0) hσ hz, SideSys.slen_eq hYax l1 hc1 hz', e]

def SignedAtAll (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k + 1)), SignedAt s.val

def LeftTermAtAll (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k + 1)), LeftTermAt s.val

end LF

theorem lemmaFAt_of {m n τ : ℕ} (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n)
    (HS : SignedAtAll m n τ) (HL : LeftTermAtAll m n τ) : LemmaFAt m n τ :=
  fun k s => lemmaF_of s.val (by omega) hτ (by omega) hn (HS k s) (HL k s)

end BurnsideOdd.Shifts12
