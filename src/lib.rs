#![feature(generic_const_exprs)]
#![allow(incomplete_features)]

//! 版本化槽表与独占守卫槽表。
//! 槽位 link 使用标准库的 `std::sync::atomic::AtomicU64`。

mod guarded;
mod slotmap;

pub use guarded::{GuardedAccessError, GuardedSlotMap, SlotGuard};
pub use slotmap::{
    CompareExchangeBitsError, DefaultKey, Iter, IterMut, Key, KeyData, ReserveError, SlotMap,
    SlotWriter,
};
