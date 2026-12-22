import BurnsideOdd.Tau10.RankPlacement_frame
import BurnsideOdd.Tau10.RankPlacement_terminal

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X Sp12Y Sp12Z

open private witnesses from BurnsideOdd.Tau10.RankPlacement_chains

open private fracTiles runTiles from BurnsideOdd.Tau10.RankPlacement_tiles

variable {m n : ℕ} {s : Final5.Stage3 m n 10 1}

variable (odd : n%2=1) (hn : 377≤n) (w : WindowBranches.Window s) (cuts : WindowBranches.ProductCuts w)
  (g : RankPlacement10 s.val w.left w.side w.right w.V w.q)
  (f : Frame (ctxR s.val) (GapMid.pw w.V 10) g.X g.pp g.qq)

private theorem rawFrac : FracPower w.V (seg g.X f.a f.b) :=
  ⟨10, f.F++f.D,f.E++f.G,by simpa only [List.append_assoc] using f.word.symm⟩

def leftEnd := max f.a (min g.L.length f.b)

def rightStart := max f.a (min (g.L.length+(g.d++g.f++g.e).length) f.b)

include odd hn cuts in
private theorem left_sites :
    TerminalSites (ctxR s.val) (seg g.X f.a (leftEnd w g f)) (g.pp<f.a) True := by
  let l := leftEnd w g f
  change TerminalSites _ (seg g.X f.a l) _ _
  by_cases live : f.a < l
  swap
  · rw [GapMid.seg_empty _ (by omega)];exact terminalSites_nil ..
  have ab := f.bounds
  have ll : l≤g.L.length ∧ l≤f.b := by dsimp [l,leftEnd] at *;omega
  obtain ⟨_,_,_,_,_,qx,_,_,_,_,_,alt,_⟩ := g.cut
  obtain ⟨P,u,S,I,turn,run,cut⟩ := alt.resolve_right (by omega)
  have large : StrictLarge10 m n := strictLarge_of10 odd hn (smallVerdict_of10 hn (hatMatched10 odd hn))
    (smallAdjRun_proved10 odd hn)
  have guard := leftGuardChain_of_prefix10 hn (prefixChain_of10 odd hn (gapIso10 odd hn) large)
    s w.pre cuts.win.1.2.1 w.choice g P u S I turn run cut (by omega) (by omega)
  have lx : g.L <+: g.X := ⟨(g.d++g.f++g.e)++g.R,by rw [g.old];simp only [List.append_assoc]⟩
  exact left_terminal10 s.val hn w.pre turn run cut guard ab.1 live.le ll.1 lx.length_le
    (S47.frac_sub (rawFrac w g f) (S71d.seg_sub _ le_rfl ll.2))

include odd hn cuts in
private theorem right_sites :
    TerminalSites (ctxR s.val) (seg g.X (rightStart w g f) f.b) True (f.b<g.qq) := by
  let k := rightStart w g f
  change TerminalSites _ (seg g.X k f.b) _ _
  by_cases live : k < f.b
  swap
  · rw [GapMid.seg_empty _ (by omega)];exact terminalSites_nil ..
  have ab := f.bounds
  have k0 : g.L.length+(g.d++g.f++g.e).length ≤ k ∧ f.a≤k := by dsimp [k,rightStart] at *;omega
  obtain ⟨_,_,_,_,pq,qx,_,_,_,_,_,_,alt⟩ := g.cut
  obtain ⟨P,u,S,turn,c1,c2⟩ := alt.resolve_right (by omega)
  by_cases pP : g.pp < P.length
  · obtain ⟨hqP,run⟩ := c1 pP
    have large : StrictLarge10 m n := strictLarge_of10 odd hn (smallVerdict_of10 hn (hatMatched10 odd hn))
      (smallAdjRun_proved10 odd hn)
    have guard := rightGuardChain_of_suffix10 hn (suffixChain_of10 odd hn (gapIso10 odd hn) large)
      s w.pre cuts.win.1.2.1 w.choice g P u S turn pP hqP run (by omega) (by omega)
    exact right_terminal10 s.val hn w.pre turn hqP run guard k0.1 live.le ab.2.2
      (S47.frac_sub (rawFrac w g f) (S71d.seg_sub _ k0.2 le_rfl))
  · rcases c2 with lt | ⟨le1,le2,c,hc,fc⟩
    · omega
    apply sites_restrict [(P.length,g.qq)] (g0:=k) (h:=f.b) le_rfl live.le le_rfl (by omega)
    · intro st mem;rw [List.mem_singleton.mp mem];exact le1
    · intro st mem;rw [List.mem_singleton.mp mem];exact ⟨c,hc,fc⟩
    · intro st mem _ _;rw [List.mem_singleton.mp mem];exact Or.inl ⟨trivial,by simp only;omega⟩
    · intro i j ai ij jb miss
      rcases ij.eq_or_lt with eq | lt
      · rw [eq,GapMid.seg_empty _ le_rfl];exact P719a.lr_nil
      · exact absurd ⟨by simp only;omega,by simp only;omega⟩
          (miss i le_rfl lt _ (List.mem_singleton_self _))

variable {C : RankCtx (Fin m × Bool)}

theorem left_front {F D N U : Wd m} (fp : PeriodSlot C F) (dr : P719a.Lr D)
    (np : PeriodSlot C N) (ur : P719a.Lr U) (alt : N=[] ∨ F=[] ∧ D=[]) :
    Tiles C (F++D++N++U) 1 3 := by
  rcases alt with rfl | ⟨rfl,rfl⟩
  · simpa using (((fracTiles fp).append (runTiles dr)).append (runTiles ur))
  · simpa using ((fracTiles np).append (runTiles ur)).mono le_rfl (by decide : 2≤3)

theorem right_tail {U N E G : Wd m} (ur : P719a.Lr U) (np : PeriodSlot C N)
    (er : P719a.Lr E) (gp : PeriodSlot C G) (alt : N=[] ∨ E=[] ∧ G=[]) :
    Tiles C (U++N++E++G) 1 3 := by
  rcases alt with rfl | ⟨rfl,rfl⟩
  · simpa using (((runTiles ur).append (runTiles er)).append (fracTiles gp))
  · simpa using ((runTiles ur).append (fracTiles np)).mono le_rfl (by decide : 2≤3)

include odd hn cuts in
theorem arms :
    ∃ lfront li ri rtail : Wd m,
      f.F++f.D++seg g.X f.a (leftEnd w g f) = lfront++li ∧
      seg g.X (rightStart w g f) f.b++f.E++f.G = ri++rtail ∧
      Tiles (ctxR s.val) lfront 1 3 ∧ PeriodSlot (ctxR s.val) li ∧
      PeriodSlot (ctxR s.val) ri ∧ Tiles (ctxR s.val) rtail 1 3 ∧
      li <:+ seg g.X f.a (leftEnd w g f) ∧ ri <+: seg g.X (rightStart w g f) f.b := by
  have root : ∃ c, c ∈ (ctxR s.val).Root := ⟨_,w.pre.2.2.1.1⟩
  have sh := WindowStream.stream_short s.val hn w.pre _ (rawFrac w g f)
  have ab := f.bounds
  have sl : S47.Short (ctxR s.val) 63 (seg g.X f.a (leftEnd w g f)) :=
    fun c hc z hz => (sh.mono (by decide : 53≤63)) c hc z
      (hz.trans (S71d.seg_sub _ le_rfl (by dsimp [leftEnd];omega)))
  have sr : S47.Short (ctxR s.val) 63 (seg g.X (rightStart w g f) f.b) :=
    fun c hc z hz => (sh.mono (by decide : 53≤63)) c hc z
      (hz.trans (S71d.seg_sub _ (le_max_left ..) le_rfl))
  obtain ⟨N,U,I,leq,NP,UU,IP,off,_⟩ := terminal_sites_spell root sl (left_sites odd hn w cuts g f)
  obtain ⟨J,V,O,req,JP,VU,OP,_,off'⟩ := terminal_sites_spell root sr (right_sites odd hn w cuts g f)
  exact ⟨_,I,J,_,by rw [leq];simp only [List.append_assoc],by rw [req];simp only [List.append_assoc],
    left_front f.leftP f.leftU NP UU (or_iff_not_imp_left.mpr fun h => f.leftClip (not_not.mp (h ∘ off))),
    IP,JP,right_tail VU OP f.rightU f.rightP (or_iff_not_imp_left.mpr fun h => f.rightClip (not_not.mp (h ∘ off'))),
    leq ▸ List.suffix_append _ _,req ▸ (List.prefix_append _ _).trans (List.prefix_append _ _)⟩

end BurnsideOdd.RankPlacement
