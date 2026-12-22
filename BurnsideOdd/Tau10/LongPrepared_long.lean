import BurnsideOdd.Tau10.LongPrepared_order

namespace BurnsideOdd.LongPrepared

open RankR

theorem longExcluded : BurnsideOdd.PreparedLayout.LongTarget := by
  intro m n odd floor k s w cuts _ long
  obtain ⟨a,ha,⟨agreement⟩⟩ := maximal_agreement s.val floor w.pre.2.1 long
  exact row_impossible (physical_row floor odd w cuts) w.pre.2.1.1.length_pos
    (hyps s.val (by omega) (by decide) (by omega)).1 ha agreement
    (WindowStream.stream_short s.val floor w.pre)

end BurnsideOdd.LongPrepared
