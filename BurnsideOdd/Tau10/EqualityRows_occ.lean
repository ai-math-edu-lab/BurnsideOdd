import BurnsideOdd.Tau10.EqualityRows_sync
import BurnsideOdd.Tau11.LayoutOrdinary_glue

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem seg_winv {α : Type*} (inv : α → α) (L : List α) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ L.length) :
    S71d.seg (winv inv L) i j = winv inv (S71d.seg L (L.length - j) (L.length - i)) := by
  have e := GapMid.split3 L (show L.length - j ≤ L.length - i by omega) (by omega)
  have e2 : winv inv L = winv inv (L.drop (L.length - i)) ++
      winv inv (S71d.seg L (L.length - j) (L.length - i)) ++ winv inv (L.take (L.length - j)) := by
    conv_lhs => rw [e]
    simp only [winv_append, List.append_assoc]
  have h := GapMid.seg_eq e2
  rw [winv_length, winv_length, List.length_drop, GapMid.length_seg L (by omega) (by omega)] at h
  rw [show L.length - (L.length - i) = i by omega,
    show i + (L.length - i - (L.length - j)) = j by omega] at h
  exact h

variable {s : Final5.Stage3 m n 10 (k+1)}

theorem seam_occ (odd : n%2=1) (floor : 377 ≤ n) {Z F P x b mid : Wd m}
    (a : Face s Z P b mid) (f : FactorTurn s F P x b) (canF : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (oldZ : Z ∈ (ctxR s.val).Can) (cap : a.bare.length < 32*b.length)
    (short : mid.length < 12*b.length) {d : Wd m} (rootd : d ∈ (ctxR s.val).Root)
    (mark : GapMid.pw d 10 <:+: mid) (htrim : a.trim.length < 10*b.length)
    (seed : 11*b.length ≤ x.length)
    {Z₁ N Z₂ : Wd m} (hZ : Z = Z₁ ++ N ++ Z₂) (nf : ¬ (ctxR s.val).IsFrac N)
    (hNE : (Z₁ ++ N).length ≤ (a.pre ++ mid).length) :
    ∃ i' j' c₀, (ctxR s.val).MaxOcc (f.W.take i') (S71d.seg f.W i' j') (f.W.drop j') ∧
      j' ≤ f.W.length ∧ i' ≤ j' ∧ c₀ ∈ (ctxR s.val).Root ∧
      FracPower c₀ (S71d.seg f.W i' j') ∧ c₀.length = b.length ∧
      Z₁.length < i' ∧ i' ≤ a.pre.length ∧ i' ≤ (f.L ++ f.D₃).length ∧
      (f.L ++ f.D₃ ++ f.M).length ≤ j' ∧ (a.pre ++ mid).length ≤ j' ∧
      j' + a.trim.length + x.length < a.pre.length + n*b.length + 10*b.length ∧
      126*b.length < j' - i' ∧
      FracPower c₀ (S71d.seg Z i' (a.pre ++ mid).length) ∧
      f.W = f.L ++ f.D₃ ++ f.M ++ f.E₃ ++ f.R ∧ a.pre ++ mid <+: f.W := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨trail, hmid, base, word, hW⟩ := a.synchronize f odd floor canF oldZ cap short rootd mark
  obtain ⟨small, smallE, large⟩ := factor_lengths f odd floor canF
  have hb := f.turn.root
  have bp := (ax.root_primitive _ hb).length_pos
  have hWW : f.W = f.L ++ f.D₃ ++ f.M ++ f.E₃ ++ f.R := by rw [f.turn.hB, f.two.hres]
  have lb := congrArg List.length base
  have lw := congrArg List.length word
  have lv := congrArg List.length f.two.hv
  have lneg := f.negative.length
  change (x ++ f.t).length + f.v.length = n*b.length at lneg
  simp only [List.length_append] at lb lw lv lneg
  have lmid := hmid.length_le
  have ray : f.v <+: GapMid.pw (inverseWord s b) n := ⟨_, f.negative.append_winv⟩
  have fv : FracPower (inverseWord s b) f.v := ⟨n, ray.isInfix⟩
  have trailSuf : trail <:+ f.D₂ ++ f.M := ⟨a.trim, base⟩
  have dmPre : f.D₂ ++ f.M <+: f.v := by rw [f.two.hv]; exact List.prefix_append _ _
  have ftrail : FracPower (inverseWord s b) trail :=
    S47.frac_sub fv (trailSuf.isInfix.trans dmPre.isInfix)
  have fM : FracPower (inverseWord s b) f.M :=
    S47.frac_sub fv (List.IsInfix.trans ⟨f.D₂, [], by simp⟩ dmPre.isInfix)

  have Wpre : f.W = a.pre ++ trail ++ (f.E₃ ++ f.R) := hW
  have Wl := congrArg List.length hWW
  simp only [List.length_append] at Wl
  obtain ⟨endM, hendM⟩ : ∃ e, e = a.pre.length + trail.length := ⟨_, rfl⟩
  obtain ⟨startM, hstartM⟩ : ∃ e, e = (f.L ++ f.D₃).length := ⟨_, rfl⟩
  have sl : startM = f.L.length + f.D₃.length := by rw [hstartM, List.length_append]
  obtain ⟨s0, hs0⟩ : ∃ e, e = min a.pre.length startM := ⟨_, rfl⟩
  have endW : endM ≤ f.W.length := by omega
  have segTrail : S71d.seg f.W a.pre.length endM = trail := by
    have := GapMid.seg_eq Wpre; rwa [← hendM] at this
  have segM : S71d.seg f.W startM endM = f.M := by
    have h' : f.W = (f.L ++ f.D₃) ++ f.M ++ (f.E₃ ++ f.R) := by
      rw [hWW]; simp only [List.append_assoc]
    have := GapMid.seg_eq h'
    rwa [← hstartM, show startM + f.M.length = endM by rw [sl]; omega] at this
  have hY : FracPower (inverseWord s b) (S71d.seg f.W s0 endM) := by
    by_cases hc : a.pre.length ≤ startM
    · rw [show s0 = a.pre.length by omega, segTrail]; exact ftrail
    · rw [show s0 = startM by omega, segM]; exact fM
  have lenY := GapMid.length_seg f.W (show s0 ≤ endM by omega) endW
  obtain ⟨i', j', h1, h2, h3, h4, hmax⟩ := GapMid.maxOcc_ext (ctxR s.val) f.W
    (show s0 ≤ endM by omega) endW ⟨inverseWord s b, ax.root_inv _ hb, hY⟩
  obtain ⟨c₀, hc₀, fc₀⟩ := hmax.1
  have c0p := (ax.root_primitive _ hc₀).length_pos
  have fY0 : FracPower c₀ (S71d.seg f.W s0 endM) := S47.frac_sub fc₀ (seg_sub _ h1 h2)
  have ibl : (inverseWord s b).length = b.length := winv_length _ _
  have lenc : c₀.length = b.length := by
    have := ax.root_length_eq (ax.root_inv _ hb) hc₀ hY fY0
      (by rw [lenY, ibl]; change 11 * b.length ≤ _; omega)
    rwa [ibl] at this

  have Zpre : Z = (a.pre ++ mid) ++ a.post := a.word
  obtain ⟨tm, htm⟩ := hmid
  have Wpre2 : f.W = (a.pre ++ mid) ++ (tm ++ (f.E₃ ++ f.R)) := by
    rw [Wpre, ← htm]; simp only [List.append_assoc]
  have commonSeg (u v : ℕ) (hv : v ≤ (a.pre ++ mid).length) :
      S71d.seg Z u v = S71d.seg f.W u v := by
    rw [Zpre, Wpre2, LayoutOrdinary.seg_append_left hv, LayoutOrdinary.seg_append_left hv]
  have pmid : (a.pre ++ mid).length ≤ endM := by
    simp only [List.length_append] at hNE ⊢; omega

  have nearEnd : Z₁.length < i' := by
    by_contra! hle
    apply nf
    have hn := GapMid.seg_eq hZ
    refine ⟨c₀, hc₀, ?_⟩
    rw [← hn, commonSeg _ _ (by simpa only [List.length_append] using hNE)]
    apply S47.frac_sub fc₀
    apply seg_sub _ hle
    simp only [List.length_append] at hNE pmid ⊢; omega

  obtain ⟨yE, hyE⟩ : ∃ y, y = S71d.seg f.W endM j' := ⟨_, rfl⟩
  have ylen : yE.length = j' - endM := by rw [hyE, GapMid.length_seg f.W h2 h4]
  have yPre : yE <+: f.E₃ ++ f.R := by
    have h' : f.W = (f.L ++ f.D₃ ++ f.M) ++ (f.E₃ ++ f.R) := by
      rw [hWW]; simp only [List.append_assoc]
    have e : (f.L ++ f.D₃ ++ f.M).length = endM := by simp only [List.length_append]; omega
    rw [hyE, h', ← e, LayoutOrdinary.seg_of_append (by rw [e]; exact h2)]
    exact List.take_prefix _ _
  have f1 : FracPower c₀ (trail ++ yE) := by
    rw [hyE, ← segTrail, GapMid.seg_append f.W (by omega) h2 h4]
    exact S47.frac_sub fc₀ (seg_sub _ (by omega) le_rfl)
  have rayEq : f.v ++ winv (ctxR s.val).inv (x ++ f.t) = GapMid.pw (inverseWord s b) n :=
    f.negative.append_winv
  have f2 : FracPower (inverseWord s b)
      (trail ++ (f.E₁ ++ winv (ctxR s.val).inv (x ++ f.t) ++ GapMid.pw (inverseWord s b) yE.length)) := by
    refine ⟨n + yE.length, a.trim, [], ?_⟩
    change _ = GapMid.pw (inverseWord s b) (n + yE.length)
    rw [GapMid.pw_add, ← rayEq, f.two.hv, List.append_nil]
    simp only [List.append_assoc]
    rw [← List.append_assoc a.trim trail, base]
    simp only [List.append_assoc]
  have ple : yE.length ≤ (f.E₁ ++ winv (ctxR s.val).inv (x ++ f.t) ++
      GapMid.pw (inverseWord s b) yE.length).length := by
    simp only [List.length_append, length_pw, ibl]
    have : yE.length ≤ yE.length * b.length := Nat.le_mul_of_pos_right _ bp
    omega
  have yRay := LayoutOrdinary.period_prefix c0p (by rw [ibl, lenc]) f1 f2
    (by rw [lenc]; omega) ple
  have hcan : P ++ (x ++ f.t) ++ f.S ∈ (ctxR s.val).Can := by rw [← f.above]; exact f.turn.can
  have uLe : (x ++ f.t).length < n * b.length := by
    simp only [List.length_append]; omega
  have far := ax.lemma_4_35_right b hb P (x ++ f.t) f.S f.v hcan f.turn.max f.negative
    (by change 10 * b.length ≤ _; simp only [List.length_append]; omega) uLe
    f.L f.D₁ f.D₂ f.D₃ f.M f.E₁ f.E₂ f.E₃ f.R f.two yE yE.length yPre yRay
  have sideE3 : (ctxR s.val).Side f.E₃ := ⟨_,_,_,f.two.triE,Or.inr (Or.inr rfl)⟩
  have ysmall : yE.length < 10 * b.length := by
    by_cases hm : f.E₃.length ≤ f.E₁.length
    · rw [Nat.max_eq_left hm] at far; omega
    · rw [Nat.max_eq_right (by omega)] at far
      have yin : yE <+: f.E₃ := List.prefix_of_prefix_length_le yPre (List.prefix_append _ _) far
      have fy : FracPower c₀ yE := by
        rw [hyE]; exact S47.frac_sub fc₀ (seg_sub _ (by omega) le_rfl)
      have := S47.side_short ax sideE3 c₀ hc₀ yE yin.isInfix fy
      rw [lenc] at this
      exact this
  refine ⟨i', j', c₀, hmax, h4, h3, hc₀, fc₀, lenc, nearEnd, by omega, by omega, ?_, by omega,
    by omega, by omega, ?_, hWW, ⟨_, Wpre2.symm⟩⟩
  · simp only [List.length_append]; omega
  · rw [commonSeg _ _ le_rfl]
    exact S47.frac_sub fc₀ (seg_sub _ le_rfl (by omega))

end BurnsideOdd.TenRows.EqualityRows
