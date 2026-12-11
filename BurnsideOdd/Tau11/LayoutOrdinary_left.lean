import BurnsideOdd.Tau11.LayoutOrdinary_align
import BurnsideOdd.Tau11.LayoutCuts_guards

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls LayoutCuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem scanX (g : ProductCuts w) : g.X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126) := by
  have h := g.win.1.2.2.2.1.1.2.2.2.2.1
  convert h using 2

theorem old_can (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) : g.X ∈ (ctxR s.val).Can := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,turn,_⟩ := c.selected
  rw [turn.hB]
  exact ax.can_mem _

theorem center_short (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (pos : c.Positioned) : c.center.length < 13*c.b.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have root := ax.root_inv _ hb
  have neg := c.below_complement
  have fv : FracPower (winv (ctxR s.val).inv c.b) c.v :=
    ⟨n,(show c.v <+: _ from ⟨_,neg.append_winv⟩).isInfix⟩
  have text : FracPower (w.V.rotate 0) c.center := by simpa using c.center_stream pos
  have short := LayoutStageNs.stream_shortUpper s.val ax w.pre.2.1.1
    (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) tight 0 text
  have lc := short _ root _ (List.infix_refl _) (S47.frac_sub fv c.center_bare)
  simpa only [winv_length] using lc

theorem left_face (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) :
    ∃ a : Face s g.X c.P c.b c.center, a.pre = c.armL ++ c.sideL ∧ a.bare = c.v := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨left,hL⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨right,hR⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  have neg := c.below_complement
  have vert := SelectedNs.recut_vertex ax c.two.hL c.two.triD (P719.decomp c.D₃ c.D₁ c.D₂) hL []
  simp only [List.append_nil] at vert
  refine ⟨⟨c.armL ++ c.sideL, c.sideR ++ c.armR, left, right, c.v, ?_, ?_, ⟨_,neg.append_winv⟩,
    vert⟩, rfl, rfl⟩
  · simpa only [List.append_assoc] using c.split
  · rw [c.two.hv, ← hL, ← hR]
    simp only [LayoutCuts.Seam.center, List.append_assoc]

abbrev commonL (c : LayoutCuts.Seam g A B) : Wd m := c.armL ++ c.sideL ++ c.center

theorem commonL_X (c : LayoutCuts.Seam g A B) : g.X = commonL c ++ (c.sideR ++ c.armR) := by
  simpa only [commonL, List.append_assoc] using c.split

theorem left_common (c : LayoutCuts.Seam g A B) (odd : n%2=1) (floor : 413 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned) (f : FactorTurn s A c.P c.x c.b) :
    ∃ r, f.W = commonL c ++ r := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨a, hpre, hbare⟩ := left_face c floor
  obtain ⟨canA,_⟩ := c.selected
  obtain ⟨vb,_,_,_⟩ := c.seam_lengths floor tight pos
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have mark : GapMid.pw (w.a₀++w.a₁) 11 <:+: c.center := pat.pow.trans (c.center_mark pos)
  obtain ⟨trail, hmid, _, _, hW⟩ := a.synchronize f odd floor canA (old_can c floor)
    (by rw [hbare]; exact vb) (center_short c floor tight pos) pat.root mark
  obtain ⟨r, hr⟩ := hmid
  refine ⟨r ++ (f.E₃ ++ f.R), ?_⟩
  rw [hW, hpre, ← hr]
  simp only [commonL, List.append_assoc]

theorem turnStep_of {F P x b : Wd m} (f : FactorTurn s F P x b) (hx : x ≠ []) :
    P719a.TurnStep (ctxR s.val) F f.W :=
  ⟨P, x ++ f.t, f.S, b, f.v, f.turn, by simp [hx]⟩

theorem factor_W_can {F P x b : Wd m} (f : FactorTurn s F P x b) (floor : 413 ≤ n) :
    f.W ∈ (ctxR s.val).Can := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  rw [f.turn.hB]
  exact ax.can_mem _

theorem y_ne_nil (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (pos : c.Positioned) : inverseWord s c.y ≠ [] := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  have bp := (ax.root_primitive _ hb).length_pos
  obtain ⟨_,_,_,ly⟩ := c.seam_lengths floor tight pos
  intro h
  have : (inverseWord s c.y).length = 0 := by rw [h]; rfl
  rw [inverseWord, winv_length] at this
  omega

theorem x_ne_nil (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (pos : c.Positioned) : c.x ≠ [] := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  have bp := (ax.root_primitive _ hb).length_pos
  obtain ⟨_,_,lx,_⟩ := c.seam_lengths floor tight pos
  intro h
  have : c.x.length = 0 := by rw [h]; rfl
  omega

theorem guard_in_W (c : LayoutCuts.Seam g A B) (odd : n%2=1) (floor : 413 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned) (f : FactorTurn s A c.P c.x c.b) :
    ∃ P u S D S', Turned s.val (tieCR s.val) g.X P u S ∧ (ctxR s.val).Side D ∧
      S = D ++ g.X.drop g.pp ∧ P.length+u.length+D.length = g.pp ∧ P ++ u <+: A ∧
      (ctxR s.val).LongOcc 58 f.W P u S' := by
  obtain ⟨P,u,S,D,on,side,tail,len,pA⟩ := c.left_guard floor pos
  obtain ⟨r, hW⟩ := left_common c odd floor tight pos f
  have occ : (ctxR s.val).LongOcc 58 (commonL c ++ (c.sideR ++ c.armR)) P u S := by
    rw [← commonL_X c]; exact on.1
  obtain ⟨lo,_⟩ := c.positive_copy pos
  have hlt : P.length + u.length < (commonL c).length := by
    simp only [commonL, List.length_append, LayoutCuts.Seam.l] at lo ⊢
    omega
  obtain ⟨S',occ'⟩ := L519.longOcc_common_prefix (R' := r) occ hlt
  exact ⟨P,u,S,D,S',on,side,tail,len,pA,hW ▸ occ'⟩

end BurnsideOdd.LayoutOrdinary
