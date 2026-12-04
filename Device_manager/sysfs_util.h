// sysfs_util.h - small helpers for reading Linux sysfs.
#pragma once

#include <cstdint>
#include <string>
#include <vector>

namespace hwio {
namespace sysfs {

void setRoot(const std::string& root);   // default "/sys" (override for testing)
const std::string& root();

std::string trim(const std::string& s);
std::string readAttr(const std::string& path);              // first line, trimmed
std::vector<std::string> readLines(const std::string& path);
bool exists(const std::string& path);
bool isRealDir(const std::string& path);                    // no symlink follow
std::vector<std::string> listDir(const std::string& path);  // sorted, no . / ..
std::string linkBase(const std::string& path);              // basename of symlink target

bool startsWith(const std::string& s, const std::string& prefix);
bool containsCI(const std::string& hay, const std::string& needle);
uint64_t hexVal(const std::string& s, uint64_t def = 0);
long decVal(const std::string& s, long def = -1);
std::string hex(uint64_t v, int digits);
std::string sizeStr(uint64_t bytes);

}  // namespace sysfs
}  // namespace hwio
