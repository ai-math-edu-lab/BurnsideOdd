import BurnsideOdd.Tau10.SlackRows_ordinary_clip
import BurnsideOdd.Tau10.SlackRows_two_clip_row

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid EqualityRows S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private grid_down from BurnsideOdd.Tau10.SlackRows_extension_band in
theorem two_clip_excluded (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (row : (r.kind,Budget.tuple r.b)=(.P,0,2,2,2,1,4)) : False := by
  obtain ⟨vac,h,ord⟩ := two_clip_remaining r odd floor row
  have key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack := by simp [ledger,row]
  have ec := congrArg (fun t : Family × Tuple => t.2.2.1) row
  change r.b.clips=2 at ec
  have cnt := congrArg (fun t : Tuple => t.2.1) r.counts
  change r.b.clips=bit (r.a.clipped false)+bit (r.a.clipped true) at cnt
  have both : ∀ d,r.a.clipped d := by
    intro d
    by_cases l : r.a.clipped false <;> by_cases g : r.a.clipped true <;>
      simp_all [bit] <;> cases d <;> assumption
  obtain ⟨c,a,e,fl,fr,i,on,pre,g,_,marked,left,ends⟩ := ordinary_reflected_high r key odd floor vac h ord
  have early := left_clip_before r key odd floor vac (both false) e on pre g left
  have right := ends _ w.pre.2.2.1.1 (marked early)
  obtain ⟨q,Q,b,eq,mx,⟨tail,ht⟩,_,_,_,_,_,scan,image⟩ := right
  let I := e.back++c.center++e.front
  let inv := inverseWord s
  let Co := inv e.right++inv I
  have orig : r.a.cuts.X=e.left++I++e.right := a.word.trans (by rw [e.nearX,e.farX];simp only [I,List.append_assoc])
  have ex : inv r.a.cuts.X=Co++inv e.left := by simpa only [inv,Co,inverseWord,winv_append,List.append_assoc] using congrArg inv orig
  have ew : fr.W=Co++(tail++Q) := eq.trans (by rw [←ht];simp only [Co,I,inv,List.append_assoc])
  obtain ⟨P,u,S,guard,loc,keep⟩ := reflected_guard r key floor
  have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (EqualityRows.scanX r.a.cuts)
  apply clip_conflict85 floor sx scan ex ew image guard keep
  obtain ⟨j,splits,gg,startJ,_⟩ := four_consecutive r key floor vac
  have coord {x t} (hit : r.a.firstSplit x=some t) : start w x<t ∧ t<start w x+w.mark.length := by
    simpa using List.find?_some (show (r.a.ordered.map Span.hi).find? _=some t from hit)
  have ij := coord (List.cons.inj g).1
  have jj := coord (List.cons.inj splits).1
  have id : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have := marks_order (w:=w) lt;omega
    · exact eq
    · have := marks_order (w:=w) gt;omega
  subst j
  have split := congrArg (fun l : List (Option ℕ) => l[3]?) g
  have cr := coord (show r.a.firstSplit (i+3)=some (visible w (r.a.bd 5)) by simpa [innerCuts] using split)
  have count := (two_clip_counts r key odd floor both true).1.ge
  apply band_clip_R r floor (both true) count (j:=i+3) (v:=i+1) ⟨gg,cr⟩
    (grid_down (by omega) gg) (by omega) (startJ.trans (RowConstruction.start_mono _ (by omega))) ex ew _ loc
  have step := marks_order (w:=w) (show i < i+1 by omega)
  have cc := congrArg List.length ex
  simp only [List.length_append,inv,inverseWord,winv_length] at cc
  have le : rawPos r.a (start w i+w.mark.length)≤rawPos r.a (start w (i+1)) :=
    Nat.add_le_add_left (Nat.sub_le_sub_right step _) _
  change r.a.cuts.X.length-rawPos r.a (start w (i+1))≤Co.length
  omega

theorem two_clip_leaf (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.P,0,2,2,2,1,4) := by
  intro k s w r row
  exact two_clip_excluded r odd floor row

end BurnsideOdd.TenRows.SlackRows
